import Target

def binaryKey : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => (a%2)*2^k + binaryKey k (a/2)

theorem binaryKey_lt_pow (k a : ℕ) : binaryKey k a < 2^k := by
  induction k generalizing a with
  | zero => simp [binaryKey]
  | succ k ih =>
    have key := ih (a/2)
    have h : a%2 = 0 ∨ a%2 = 1 := by omega
    rcases h with h | h <;> simp [binaryKey, h, pow_succ] <;> omega

theorem binaryKey_lt_iff (k a b : ℕ) :
    binaryKey (k+1) a < binaryKey (k+1) b ↔
      a%2 < b%2 ∨ (a%2 = b%2 ∧ binaryKey k (a/2) < binaryKey k (b/2)) := by
  have ha := binaryKey_lt_pow k (a/2)
  have hb := binaryKey_lt_pow k (b/2)
  have ha2 : a%2 = 0 ∨ a%2 = 1 := by omega
  have hb2 : b%2 = 0 ∨ b%2 = 1 := by omega
  rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
    simp [binaryKey, h1, h2] <;> omega

theorem binaryKey_inj (k a b : ℕ) (ha : a < 2^k) (hb : b < 2^k)
    (he : binaryKey k a = binaryKey k b) : a = b := by
  induction k generalizing a b with
  | zero => simp at ha hb; omega
  | succ k ih =>
    have hka := binaryKey_lt_pow k (a/2)
    have hkb := binaryKey_lt_pow k (b/2)
    have ha2 : a%2 = 0 ∨ a%2 = 1 := by omega
    have hb2 : b%2 = 0 ∨ b%2 = 1 := by omega
    have hbit : a%2 = b%2 := by
      rcases ha2 with haa | haa <;> rcases hb2 with hbb | hbb <;>
        simp [binaryKey, haa, hbb] at he ⊢ <;> omega
    have hhalf : a/2 = b/2 := by
      apply ih
      · rw [pow_succ] at ha
        omega
      · rw [pow_succ] at hb
        omega
      · simpa [binaryKey, hbit] using he
    omega

theorem binaryKey_progression_turn (k a d : ℕ) (hd : 0 < d) (ha : a+2*d < 2^k) :
    binaryKey k a < binaryKey k (a+d) ↔
      ¬ binaryKey k (a+d) < binaryKey k (a+2*d) := by
  induction k generalizing a d with
  | zero => simp at ha; omega
  | succ k ih =>
    rw [binaryKey_lt_iff, binaryKey_lt_iff]
    by_cases he : d%2 = 0
    · have h0 : a%2 = (a+d)%2 := by omega
      have h1 : (a+d)%2 = (a+2*d)%2 := by omega
      have h2 : (a+d)/2 = a/2 + d/2 := by omega
      have h3 : (a+2*d)/2 = a/2 + 2*(d/2) := by omega
      have hs : a/2+2*(d/2) < 2^k := by rw [pow_succ] at ha; omega
      rw [← h1, ← h0]
      simp only [lt_self_iff_false, false_or, true_and, h3, h2]
      exact ih (a/2) (d/2) (by omega) hs
    · have h0 : a%2 ≠ (a+d)%2 := by omega
      have h1 : (a+d)%2 ≠ (a+2*d)%2 := by omega
      have h2 : a%2 = (a+2*d)%2 := by omega
      simp only [h1, false_and, or_false, h2]
      omega

theorem binaryKey_extend (k a : ℕ) (ha : a < 2^k) :
    binaryKey (k+1) a = 2 * binaryKey k a := by
  induction k generalizing a with
  | zero =>
    have h : a = 0 := by simpa using ha
    simp [h, binaryKey]
  | succ k ih =>
    have hhalf : a/2 < 2^k := by rw [pow_succ] at ha; omega
    change (a%2)*2^(k+1) + binaryKey (k+1) (a/2) =
      2 * ((a%2)*2^k + binaryKey k (a/2))
    rw [ih _ hhalf, pow_succ]
    ring

theorem binaryKey_progression_pair (k a d : ℕ) (hd : 0 < d) (ha : a+3*d < 2^k) :
    binaryKey k a < binaryKey k (a+d) ↔
      binaryKey k (a+2*d) < binaryKey k (a+3*d) := by
  have hleft := binaryKey_progression_turn k a d hd (by omega)
  have hright := binaryKey_progression_turn k (a+d) d hd (by omega)
  rw [show a+d+d = a+2*d by omega, show a+d+2*d = a+3*d by omega] at hright
  tauto

def binaryBefore (k : ℕ) (rev : Bool) (a b : ℕ) : Prop :=
  if rev then binaryKey k b < binaryKey k a else binaryKey k a < binaryKey k b

theorem binaryBefore_extend (k : ℕ) (rev : Bool) (a b : ℕ)
    (ha : a < 2^k) (hb : b < 2^k) :
    binaryBefore (k+1) rev a b ↔ binaryBefore k rev a b := by
  cases rev <;> simp [binaryBefore, binaryKey_extend k a ha, binaryKey_extend k b hb]

theorem binaryBefore_progression_three (k : ℕ) (rev : Bool) (a d : ℕ)
    (hd : 0 < d) (ha : a+2*d < 2^k) :
    ¬ (binaryBefore k rev a (a+d) ∧ binaryBefore k rev (a+d) (a+2*d)) := by
  have h := binaryKey_progression_turn k a d hd ha
  cases rev <;> simp only [binaryBefore, Bool.false_eq_true, ite_false, ite_true]
  · tauto
  · intro hp
    exact (not_lt_of_ge hp.1.le) (h.mpr (not_lt_of_ge hp.2.le))

theorem binaryBefore_progression_split (k : ℕ) (rev : Bool) (a d : ℕ)
    (hd : 0 < d) (ha : a+3*d < 2^k) :
    ¬ (binaryBefore k rev a (a+d) ∧ binaryBefore k (!rev) (a+2*d) (a+3*d)) := by
  have h := binaryKey_progression_pair k a d hd ha
  cases rev <;> simp only [binaryBefore, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true]
  · intro hp
    exact (not_lt_of_ge hp.2.le) (h.mp hp.1)
  · intro hp
    exact (not_lt_of_ge hp.1.le) (h.mpr hp.2)

theorem binaryBefore_extend_le (k l : ℕ) (hkl : k ≤ l) (rev : Bool)
    (a b : ℕ) (ha : a < 2^k) (hb : b < 2^k) :
    binaryBefore l rev a b ↔ binaryBefore k rev a b := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hkl ih =>
    have hp : 2^k ≤ 2^l := Nat.pow_le_pow_right (by decide) hkl
    exact (binaryBefore_extend l rev a b (ha.trans_le hp) (hb.trans_le hp)).trans ih

def hoBinary (a b : ℕ) : Prop :=
  ∃ k, a < 2 ^ k ∧ b < 2 ^ k ∧ binaryBefore k true a b

theorem hoBinary_at {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    hoBinary a b ↔ binaryBefore k true a b := by
  refine ⟨?_, fun h => ⟨k, ha, hb, h⟩⟩
  rintro ⟨j, haj, hbj, hj⟩
  rcases le_total j k with hjk | hkj
  · exact (binaryBefore_extend_le j k hjk true a b haj hbj).mpr hj
  · exact (binaryBefore_extend_le k j hkj true a b ha hb).mp hj

theorem hoBinary_parity (a b : ℕ) :
    hoBinary a b ↔ b % 2 < a % 2 ∨ (a % 2 = b % 2 ∧ hoBinary (a / 2) (b / 2)) := by
  let k := a + b + 1
  have hpow : k < 2 ^ k := Nat.lt_two_pow_self
  have ha : a < 2 ^ k := (show a < k by unfold k; omega).trans hpow
  have hb : b < 2 ^ k := (show b < k by unfold k; omega).trans hpow
  have ha' : a < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hb' : b < 2 ^ (k + 1) := by rw [pow_succ]; omega
  rw [hoBinary_at ha' hb', hoBinary_at (show a / 2 < 2 ^ k by omega)
    (show b / 2 < 2 ^ k by omega)]
  simp only [binaryBefore, ite_true, binaryKey_lt_iff, eq_comm]

theorem hoBinary_odd_before_even {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 0) :
    hoBinary a b := by
  exact (hoBinary_parity a b).mpr (Or.inl (by omega))

theorem hoBinary_no_middle {a b c : ℕ} (h : a + c = 2 * b) :
    ¬ (hoBinary a b ∧ hoBinary b c) := by
  intro ⟨hab, hbc⟩
  let k := a + b + c + 1
  have hpow : k < 2 ^ k := Nat.lt_two_pow_self
  have ha : a < 2 ^ k := (show a < k by unfold k; omega).trans hpow
  have hb : b < 2 ^ k := (show b < k by unfold k; omega).trans hpow
  have hc : c < 2 ^ k := (show c < k by unfold k; omega).trans hpow
  have h₁ := (hoBinary_at ha hb).mp hab
  have h₂ := (hoBinary_at hb hc).mp hbc
  rcases lt_trichotomy a c with hlt | he | hlt
  · let d := b - a
    have hmid : a + d = b := by dsimp [d]; omega
    have hlast : a + 2*d = c := by dsimp [d]; omega
    exact binaryBefore_progression_three k true a d (by dsimp [d]; omega)
      (by rwa [hlast]) ⟨by rwa [hmid], by rwa [hmid, hlast]⟩
  · subst c
    simp [binaryBefore] at h₁ h₂
    exact (not_lt_of_ge h₁.le) h₂
  · let d := b - c
    have hmid : c + d = b := by dsimp [d]; omega
    have hlast : c + 2*d = a := by dsimp [d]; omega
    apply binaryBefore_progression_three k false c d (by dsimp [d]; omega) (by rwa [hlast])
    simpa [hmid, hlast, binaryBefore] using And.intro h₂ h₁

def hoNoFour (R : ℕ → ℕ → Prop) : Prop :=
  ∀ a b c d, a + c = 2*b → b + d = 2*c →
    R a b → R b c → R c d → False

/-- The mixed-parity part of Ho's extension argument. -/
theorem ho_safe_splice {P : Set ℕ} {R S : ℕ → ℕ → Prop}
    (hR : hoNoFour R)
    (prefixClosed : ∀ a b, S a b → b ∈ P → a ∈ P)
    (prefixAgrees : ∀ a b, a ∈ P → b ∈ P → S a b → R a b)
    (oldPrefixFirst : ∀ a b, a ∈ P → b ∉ P → R a b)
    (oldTail : ∀ a b, a ∉ P → b ∉ P → hoBinary a b → R a b)
    (sameParity : ∀ a b c d, a + c = 2*b → b + d = 2*c →
      a % 2 = b % 2 → S a b → S b c → S c d → False)
    (tailAvoids : ∀ x y, x ∉ P → y ∉ P → x % 2 = 0 → y % 2 = 1 →
      y ≤ 2*x → ¬ S x y) :
    hoNoFour S := by
  intro a b c d hm₁ hm₂ hab hbc hcd
  by_cases he : a % 2 = b % 2
  · exact sameParity a b c d hm₁ hm₂ he hab hbc hcd
  have hca : c%2 = a%2 := by omega
  have hdb : d%2 = b%2 := by omega
  have hc : c ∉ P := by
    intro hc
    have hb := prefixClosed b c hbc hc
    have ha := prefixClosed a b hab hb
    apply hR a b c d hm₁ hm₂ (prefixAgrees a b ha hb hab) (prefixAgrees b c hb hc hbc)
    by_cases hd : d ∈ P
    · exact prefixAgrees c d hc hd hcd
    · exact oldPrefixFirst c d hc hd
  have hd : d ∉ P := fun hd => hc (prefixClosed c d hcd hd)
  by_cases hce : c%2 = 0
  · exact tailAvoids c d hc hd hce (by omega) (by omega) hcd
  · have hb : b ∉ P := by
      intro hb
      have ha := prefixClosed a b hab hb
      exact hR a b c d hm₁ hm₂ (prefixAgrees a b ha hb hab) (oldPrefixFirst b c hb hc)
        (oldTail c d hc hd (hoBinary_odd_before_even (by omega) (by omega)))
    exact tailAvoids b c hb hc (by omega) (by omega) (by omega) hbc

def hoComplete : List ℕ → ℕ → ℕ → Prop
  | [], a, b => hoBinary a b
  | x :: xs, a, b => if a = x then b ≠ x else b ≠ x ∧ hoComplete xs a b

theorem hoComplete_append_of_mem (xs ys : List ℕ) (a b : ℕ) (h : a ∈ xs ∨ b ∈ xs) :
    hoComplete (xs ++ ys) a b ↔ hoComplete xs a b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases ha : a = x
    · simp [hoComplete, ha]
    by_cases hb : b = x
    · simp [hoComplete, ha, hb]
    have hm : a ∈ xs ∨ b ∈ xs := by simpa [ha, hb] using h
    simpa [hoComplete, ha, hb] using ih hm

theorem hoComplete_append_of_notMem (xs ys : List ℕ) (a b : ℕ)
    (ha : a ∉ xs) (hb : b ∉ xs) :
    hoComplete (xs ++ ys) a b ↔ hoComplete ys a b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at ha hb
    simpa [hoComplete, ha.1, hb.1] using ih ha.2 hb.2

theorem hoComplete_outside (xs : List ℕ) (a b : ℕ) (ha : a ∉ xs) (hb : b ∉ xs) :
    hoComplete xs a b ↔ hoBinary a b := by
  simpa [hoComplete] using hoComplete_append_of_notMem xs [] a b ha hb

theorem hoComplete_inside_outside (xs : List ℕ) (a b : ℕ)
    (ha : a ∈ xs) (hb : b ∉ xs) : hoComplete xs a b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hb
    rcases List.mem_cons.mp ha with h | h
    · simp [hoComplete, h, hb.1]
    · by_cases ha : a = x
      · simp [hoComplete, ha, hb.1]
      · simpa [hoComplete, ha, hb.1] using ih h hb.2

theorem hoComplete_mem_of_before (xs : List ℕ) (a b : ℕ)
    (hb : b ∈ xs) (h : hoComplete xs a b) : a ∈ xs := by
  induction xs with
  | nil => simp at hb
  | cons x xs ih =>
    by_cases ha : a = x
    · simp [ha]
    by_cases hb' : b = x
    · simp [hoComplete, ha, hb'] at h
    simp only [List.mem_cons, hb', false_or] at hb
    exact List.mem_cons_of_mem _ (ih hb (by simpa [hoComplete, ha, hb'] using h))

def hoParityPart (r : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x % 2 = r then x / 2 :: hoParityPart r xs else hoParityPart r xs

theorem hoParityPart_append (r : ℕ) (xs ys : List ℕ) :
    hoParityPart r (xs ++ ys) = hoParityPart r xs ++ hoParityPart r ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : x % 2 = r <;> simp [hoParityPart, h, ih]

theorem hoParityPart_map {r s : ℕ} (hr : r < 2) (xs : List ℕ) :
    hoParityPart s (xs.map (fun x => 2 * x + r)) = if r = s then xs else [] := by
  induction xs with
  | nil => simp [hoParityPart]
  | cons x xs ih =>
    have hmod : (2 * x + r) % 2 = r := by omega
    have hdiv : (2 * x + r) / 2 = x := by omega
    by_cases h : r = s
    · subst s
      simp [hoParityPart, hmod, hdiv, ih]
    · simp [hoParityPart, hmod, ih, h]

theorem hoParityPart_complete {r : ℕ} (hr : r < 2) (xs : List ℕ) (a b : ℕ) :
    hoComplete xs (2 * a + r) (2 * b + r) ↔ hoComplete (hoParityPart r xs) a b := by
  have hmoda : (2 * a + r) % 2 = r := by omega
  have hmodb : (2 * b + r) % 2 = r := by omega
  have hdiva : (2 * a + r) / 2 = a := by omega
  have hdivb : (2 * b + r) / 2 = b := by omega
  induction xs with
  | nil =>
    simp only [hoComplete, hoParityPart]
    rw [hoBinary_parity]
    simp [hmoda, hmodb, hdiva, hdivb]
  | cons x xs ih =>
    by_cases hx : x % 2 = r
    · have he : (2 * a + r = x) ↔ a = x / 2 := by omega
      have hf : (2 * b + r = x) ↔ b = x / 2 := by omega
      simp [hoComplete, hoParityPart, hx, he, hf, ih]
    · have he : 2 * a + r ≠ x := by omega
      have hf : 2 * b + r ≠ x := by omega
      simpa [hoComplete, hoParityPart, hx, he, hf] using ih

theorem hoParityPart_mem {r : ℕ} (hr : r < 2) (xs : List ℕ) (a : ℕ) :
    a ∈ hoParityPart r xs ↔ 2 * a + r ∈ xs := by
  induction xs with
  | nil => simp [hoParityPart]
  | cons x xs ih =>
    by_cases hx : x % 2 = r
    · have he : (2 * a + r = x) ↔ a = x / 2 := by omega
      simp [hoParityPart, hx, List.mem_cons, he, ih]
    · have he : 2 * a + r ≠ x := by omega
      simp [hoParityPart, hx, List.mem_cons, he, ih]

def hoSafe (xs : List ℕ) : Prop := hoNoFour (hoComplete xs)

theorem hoSafe_parity_part {r : ℕ} (hr : r < 2) {xs : List ℕ}
    (h : hoSafe xs) : hoSafe (hoParityPart r xs) := by
  intro a b c d h₁ h₂ hab hbc hcd
  exact h (2*a+r) (2*b+r) (2*c+r) (2*d+r) (by omega) (by omega)
    ((hoParityPart_complete hr xs _ _).mpr hab)
    ((hoParityPart_complete hr xs _ _).mpr hbc)
    ((hoParityPart_complete hr xs _ _).mpr hcd)

theorem hoBinary_asymm {a b : ℕ} (h : hoBinary a b) : ¬ hoBinary b a := by
  intro h'
  obtain ⟨k, ha, hb, h⟩ := h
  have hr := (hoBinary_at hb ha).mp h'
  simp only [binaryBefore, ite_true] at h hr
  omega

/-- Appending the lifted odd extension followed by the lifted even extension preserves safety. -/
theorem hoSafe_lifted_splice (P O E : List ℕ)
    (hP : hoSafe P)
    (hO : hoSafe (hoParityPart 1 P ++ O))
    (hE : hoSafe (hoParityPart 0 P ++ E))
    (hsmall : ∀ x ∈ E, ∀ y, y % 2 = 1 → y ≤ 2 * (2*x) →
      y ∈ P ∨ y / 2 ∈ O) :
    hoSafe (P ++ O.map (fun x => 2*x+1) ++ E.map (fun x => 2*x)) := by
  let odd := O.map (fun x => 2*x+1)
  let even := E.map (fun x => 2*x)
  let Q := P ++ (odd ++ even)
  have hq (r : ℕ) (hr : r < 2) : hoSafe (hoParityPart r Q) := by
    have hEven (s : ℕ) : hoParityPart s even = if 0 = s then E else [] := by
      simpa only [add_zero, even] using hoParityPart_map (r := 0) (s := s) (by decide) E
    have hOdd (s : ℕ) : hoParityPart s odd = if 1 = s then O else [] :=
      hoParityPart_map (r := 1) (s := s) (by decide) O
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · simpa [Q, hoParityPart_append, hEven, hOdd] using hE
    · simpa [Q, hoParityPart_append, hEven, hOdd] using hO
  rw [List.append_assoc]
  change hoNoFour (hoComplete Q)
  refine ho_safe_splice (P := {a | a ∈ P}) hP ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b hab hb
    exact hoComplete_mem_of_before P a b hb
      ((hoComplete_append_of_mem P _ a b (Or.inr hb)).mp hab)
  · intro a b ha _ hab
    exact (hoComplete_append_of_mem P _ a b (Or.inl ha)).mp hab
  · exact hoComplete_inside_outside P
  · intro a b ha hb hab
    exact (hoComplete_outside P a b ha hb).mpr hab
  · intro a b c d hm₁ hm₂ he hab hbc hcd
    let r := a % 2
    have hr : r < 2 := by dsimp [r]; omega
    have e₁ : a = 2*(a/2)+r := by dsimp [r]; omega
    have e₂ : b = 2*(b/2)+r := by dsimp [r]; omega
    have e₃ : c = 2*(c/2)+r := by dsimp [r]; omega
    have e₄ : d = 2*(d/2)+r := by dsimp [r]; omega
    apply hq r hr (a/2) (b/2) (c/2) (d/2) (by omega) (by omega)
    · exact (hoParityPart_complete hr Q _ _).mp (by rwa [← e₁, ← e₂])
    · exact (hoParityPart_complete hr Q _ _).mp (by rwa [← e₂, ← e₃])
    · exact (hoParityPart_complete hr Q _ _).mp (by rwa [← e₃, ← e₄])
  · intro x y hx hy hxe hyo hle h
    have h' := (hoComplete_append_of_notMem P (odd ++ even) x y hx hy).mp h
    have hxodd : x ∉ odd := by
      intro hx
      obtain ⟨u, -, hu⟩ := List.mem_map.mp hx
      omega
    by_cases hxe' : x ∈ even
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hxe'
      have hy' := (hsmall u hu y hyo hle).resolve_left hy
      have hym : y ∈ odd := List.mem_map.mpr ⟨y/2, hy', by omega⟩
      exact hxodd (hoComplete_mem_of_before odd _ _ hym
        ((hoComplete_append_of_mem odd even _ _ (Or.inr hym)).mp h'))
    · have hx' : x ∉ odd ++ even := by simp [hxodd, hxe']
      have hy' : y ∉ odd ++ even := fun hy =>
        hx' (hoComplete_mem_of_before _ _ _ hy h')
      exact hoBinary_asymm (hoBinary_odd_before_even hyo hxe)
        ((hoComplete_outside _ _ _ hx' hy').mp h')

open Finset

theorem hoBinary_before_zero {a : ℕ} (ha : a ≠ 0) : hoBinary a 0 := by
  let k := a + 1
  have hpow : k < 2 ^ k := Nat.lt_two_pow_self
  have h : a < 2 ^ k := (show a < k by unfold k; omega).trans hpow
  have hz : 0 < 2 ^ k := by positivity
  have hbzero (t : ℕ) : binaryKey t 0 = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [binaryKey, ih]
  rw [hoBinary_at h hz]
  simp only [binaryBefore, ite_true, hbzero]
  by_contra h'
  exact ha (binaryKey_inj k a 0 h hz (by rw [hbzero]; omega))

theorem hoBinary_no_split {a b c d : ℕ} (hm₁ : a + c = 2*b) (hm₂ : b + d = 2*c) :
    ¬ (hoBinary b a ∧ hoBinary c d) := by
  intro ⟨hab, hcd⟩
  let k := a + b + c + d + 1
  have hpow : k < 2 ^ k := Nat.lt_two_pow_self
  have ha : a < 2 ^ k := (show a < k by unfold k; omega).trans hpow
  have hb : b < 2 ^ k := (show b < k by unfold k; omega).trans hpow
  have hc : c < 2 ^ k := (show c < k by unfold k; omega).trans hpow
  have hd : d < 2 ^ k := (show d < k by unfold k; omega).trans hpow
  have h₁ := (hoBinary_at hb ha).mp hab
  have h₂ := (hoBinary_at hc hd).mp hcd
  rcases lt_trichotomy a b with hlt | he | hlt
  · let t := b - a
    have e₁ : a+t=b := by dsimp [t]; omega
    have e₂ : a+2*t=c := by dsimp [t]; omega
    have e₃ : a+3*t=d := by dsimp [t]; omega
    apply binaryBefore_progression_split k false a t (by dsimp [t]; omega) (by rwa [e₃])
    simpa [e₁, e₂, e₃, binaryBefore] using And.intro h₁ h₂
  · subst b
    simp [binaryBefore] at h₁
  · let t := c - d
    have e₁ : d+t=c := by dsimp [t]; omega
    have e₂ : d+2*t=b := by dsimp [t]; omega
    have e₃ : d+3*t=a := by dsimp [t]; omega
    apply binaryBefore_progression_split k false d t (by dsimp [t]; omega) (by rwa [e₃])
    simpa [e₁, e₂, e₃, binaryBefore] using And.intro h₂ h₁

theorem hoComplete_inside_reverse {xs : List ℕ} (hs : xs.Pairwise (fun a b => hoBinary b a))
    {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs) (hab : hoComplete xs a b) :
    hoBinary b a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    by_cases hx : a = x
    · subst x
      have hb' : b ∈ xs := by
        have hh : b ≠ a := by simpa [hoComplete] using hab
        simpa [hh] using hb
      exact hs.1 _ hb'
    · by_cases hy : b = x
      · simp [hoComplete, hx, hy] at hab
      exact ih hs.2 (by simpa [hx] using ha) (by simpa [hy] using hb)
        (by simpa [hoComplete, hx, hy] using hab)

theorem hoSafe_of_reverse_sorted {xs : List ℕ}
    (hs : xs.Pairwise (fun a b => hoBinary b a)) : hoSafe xs := by
  intro a b c d hm₁ hm₂ hab hbc hcd
  by_cases hb : b ∈ xs
  · have ha := hoComplete_mem_of_before _ _ _ hb hab
    by_cases hc : c ∈ xs
    · exact hoBinary_no_middle (a := c) (b := b) (c := a) (by omega)
        ⟨hoComplete_inside_reverse hs hb hc hbc, hoComplete_inside_reverse hs ha hb hab⟩
    · have hd : d ∉ xs := fun h => hc (hoComplete_mem_of_before _ _ _ h hcd)
      exact hoBinary_no_split hm₁ hm₂
        ⟨hoComplete_inside_reverse hs ha hb hab, (hoComplete_outside _ _ _ hc hd).mp hcd⟩
  · have hc : c ∉ xs := fun h => hb (hoComplete_mem_of_before _ _ _ h hbc)
    have hd : d ∉ xs := fun h => hc (hoComplete_mem_of_before _ _ _ h hcd)
    exact hoBinary_no_middle hm₂ ⟨(hoComplete_outside _ _ _ hb hc).mp hbc,
      (hoComplete_outside _ _ _ hc hd).mp hcd⟩

theorem ho_reverse_list (T : Finset ℕ) :
    ∃ xs : List ℕ, (∀ a, a ∈ xs ↔ a ∈ T) ∧ xs.Pairwise (fun a b => hoBinary b a) := by
  classical
  let k := T.sup id + 1
  have hk (a : ℕ) (ha : a ∈ T) : a < 2 ^ k := by
    have h : id a ≤ T.sup id := Finset.le_sup (f := id) ha
    exact (show a < k by unfold k; exact Nat.lt_succ_of_le h).trans Nat.lt_two_pow_self
  let r (a b : ↥T) := binaryKey k a ≤ binaryKey k b
  let _ : IsTrans (↥T) r := ⟨fun _ _ _ => le_trans⟩
  let _ : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  let _ : Std.Antisymm r := ⟨fun a b hab hba =>
    Subtype.ext (binaryKey_inj _ _ _ (hk a a.property) (hk b b.property) (le_antisymm hab hba))⟩
  let xs := (univ : Finset ↥T).sort r
  refine ⟨xs.map Subtype.val, ?_, ?_⟩
  · intro a
    simp only [List.mem_map]
    constructor
    · rintro ⟨a, -, rfl⟩
      exact a.property
    · exact fun h => ⟨⟨a, h⟩, (Finset.mem_sort r).mpr (Finset.mem_univ _), rfl⟩
  · rw [List.pairwise_map]
    have hs : xs.Pairwise r := Finset.pairwise_sort (univ : Finset ↥T) r
    have hn : xs.Pairwise (· ≠ ·) := Finset.sort_nodup (univ : Finset ↥T) r
    refine (hs.and hn).imp ?_
    intro a b ⟨hle, hne⟩
    rw [hoBinary_at (hk b b.property) (hk a a.property)]
    simp only [binaryBefore, ite_true]
    exact lt_of_le_of_ne hle (fun he => hne
      (Subtype.ext (binaryKey_inj _ _ _ (hk a a.property) (hk b b.property) he)))

open Finset

private theorem hoComplete_zero_prefix {P S : List ℕ}
    (hP : ∀ a ∈ P, a = 0) (a b : ℕ) :
    hoComplete (P ++ (0 :: S)) a b ↔ hoComplete (0 :: S) a b := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    have h : x = 0 := hP x (by simp)
    subst x
    have hh := ih (fun a ha => hP a (List.mem_cons_of_mem _ ha))
    by_cases ha : a = 0
    · simp [hoComplete, ha]
    · by_cases hb : b = 0
      · simp [hoComplete, ha, hb]
      · simpa [hoComplete, ha, hb] using hh

theorem ho_safe_extension_bounded (m : ℕ) (P : List ℕ) (T : Finset ℕ)
    (hP : hoSafe P) (hbound : ∀ a ∈ P, a ≤ m) :
    ∃ S : List ℕ, hoSafe (P ++ S) ∧ ∀ a ∈ T, a ∈ P ++ S := by
  classical
  induction m using Nat.strong_induction_on generalizing P T with
  | h m ih =>
    by_cases hm : m = 0
    · obtain ⟨S, hs, ho⟩ := ho_reverse_list (T.erase 0)
      refine ⟨0 :: S, ?_, ?_⟩
      · have h0 : ∀ a ∈ P, a = 0 := fun a ha => by have := hbound a ha; omega
        have hbase : hoSafe (0 :: S) := by
          apply hoSafe_of_reverse_sorted
          exact List.pairwise_cons.mpr
            ⟨fun a ha => hoBinary_before_zero (Finset.mem_erase.mp ((hs a).mp ha)).1, ho⟩
        intro a b c d h₁ h₂ hab hbc hcd
        exact hbase a b c d h₁ h₂ ((hoComplete_zero_prefix h0 _ _).mp hab)
          ((hoComplete_zero_prefix h0 _ _).mp hbc) ((hoComplete_zero_prefix h0 _ _).mp hcd)
      · intro a ha
        by_cases hz : a = 0
        · simp [hz]
        · exact List.mem_append_right P (List.mem_cons_of_mem _
            ((hs a).mpr (Finset.mem_erase.mpr ⟨hz, ha⟩)))
    · have hp : m / 2 < m := by omega
      let T₀ := (T.filter fun a => a % 2 = 0).image (· / 2)
      have halfBound (r : ℕ) (hr : r < 2) (a : ℕ) (ha : a ∈ hoParityPart r P) :
          a ≤ m / 2 := by
        have h := hbound (2*a+r) ((hoParityPart_mem hr P a).mp ha)
        omega
      obtain ⟨E, he, hc₀⟩ := ih (m/2) hp (hoParityPart 0 P) T₀
        (hoSafe_parity_part (r := 0) (by decide) hP) (halfBound 0 (by decide))
      let T₁ := (T.filter fun a => a % 2 = 1).image (· / 2) ∪ range (2 * E.toFinset.sup id + 1)
      obtain ⟨O, ho, hc₁⟩ := ih (m/2) hp (hoParityPart 1 P) T₁
        (hoSafe_parity_part (r := 1) (by decide) hP) (halfBound 1 (by decide))
      refine ⟨O.map (fun x => 2*x+1) ++ E.map (fun x => 2*x), ?_, ?_⟩
      · rw [← List.append_assoc]
        apply hoSafe_lifted_splice P O E hP ho he
        intro x hx y hy hle
        have hmax : id x ≤ E.toFinset.sup id :=
          Finset.le_sup (f := id) (List.mem_toFinset.mpr hx)
        have hy' : y / 2 ∈ range (2 * E.toFinset.sup id + 1) := by
          rw [mem_range]
          change x ≤ _ at hmax
          omega
        rcases List.mem_append.mp (hc₁ _ (mem_union_right _ hy')) with h | h
        · left
          have hc := (hoParityPart_mem (r := 1) (by decide) P (y/2)).mp h
          simpa [show 2*(y/2)+1=y by omega] using hc
        · exact Or.inr h
      · intro x hx
        rw [List.mem_append]
        by_cases h : x % 2 = 0
        · have hmem : x / 2 ∈ T₀ := mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩, rfl⟩
          rcases List.mem_append.mp (hc₀ _ hmem) with hP' | he'
          · left
            have hc := (hoParityPart_mem (r := 0) (by decide) P (x/2)).mp hP'
            simpa [show 2*(x/2)+0=x by omega] using hc
          · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨x/2, he', by omega⟩))
        · have hx' : x % 2 = 1 := by omega
          have hmem : x / 2 ∈ T₁ := mem_union_left _
            (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hx'⟩, rfl⟩)
          rcases List.mem_append.mp (hc₁ _ hmem) with hP' | ho'
          · left
            have hc := (hoParityPart_mem (r := 1) (by decide) P (x/2)).mp hP'
            simpa [show 2*(x/2)+1=x by omega] using hc
          · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨x/2, ho', by omega⟩))

theorem ho_safe_extension (P : List ℕ) (T : Finset ℕ) (hP : hoSafe P) :
    ∃ S : List ℕ, hoSafe (P ++ S) ∧ ∀ a ∈ T, a ∈ P ++ S := by
  apply ho_safe_extension_bounded (P.toFinset.sup id) P T hP
  intro a ha
  exact Finset.le_sup (f := id) (List.mem_toFinset.mpr ha)

private theorem emptySafe : hoSafe [] := by
  intro a b c d h₁ _ hab hbc _
  exact hoBinary_no_middle h₁ ⟨hab, hbc⟩

private noncomputable def stepData (P : {xs : List ℕ // hoSafe xs}) (n : ℕ) :
    { S : List ℕ // hoSafe (P.val ++ S) ∧ n ∈ P.val ++ S } := by
  have h := ho_safe_extension P.val {n} P.property
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2 n (Finset.mem_singleton_self n)⟩

private noncomputable def stages : ℕ → {xs : List ℕ // hoSafe xs}
  | 0 => ⟨[], emptySafe⟩
  | n+1 =>
    let s := stages n
    let t := stepData s n
    ⟨s.val ++ t.val, t.property.1⟩

private noncomputable def stageList (n : ℕ) : List ℕ := (stages n).val

private theorem prefix_safe (n : ℕ) : hoSafe (stageList n) := (stages n).property

private theorem prefix_succ (n : ℕ) : stageList (n+1) = stageList n ++ (stepData (stages n) n).val :=
  rfl

private theorem prefix_covered (n : ℕ) : n ∈ stageList (n+1) := (stepData (stages n) n).property.2

private theorem prefix_append {m n : ℕ} (h : m ≤ n) : ∃ suffix : List ℕ, stageList n = stageList m ++ suffix := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n h ih =>
    obtain ⟨suffix, hs⟩ := ih
    exact ⟨suffix ++ (stepData (stages n) n).val, by rw [prefix_succ, hs, List.append_assoc]⟩

private noncomputable def rank (a : ℕ) : ℕ := (stageList (a+1)).idxOf a

private theorem rank_eq_at {a n : ℕ} (h : a + 1 ≤ n) : rank a = (stageList n).idxOf a := by
  obtain ⟨suffix, hs⟩ := prefix_append h
  rw [hs, List.idxOf_append_of_mem (prefix_covered a)]
  rfl

private theorem covered_at {a n : ℕ} (h : a + 1 ≤ n) : a ∈ stageList n := by
  obtain ⟨suffix, hs⟩ := prefix_append h
  rw [hs]
  exact List.mem_append_left _ (prefix_covered a)

private theorem rank_injective : Function.Injective rank := by
  intro a b he
  let n := a + b + 1
  have ha : a+1 ≤ n := by unfold n; omega
  have hb : b+1 ≤ n := by unfold n; omega
  let xs := stageList n
  have hlt (x : ℕ) (hx : x+1 ≤ n) : xs.idxOf x < xs.length :=
    List.idxOf_lt_length_of_mem (covered_at hx)
  have hi : xs.idxOf a = xs.idxOf b := (rank_eq_at ha).symm.trans (he.trans (rank_eq_at hb))
  have hget₁ := List.getElem_idxOf (hlt a ha)
  have hget₂ := List.getElem_idxOf (hlt b hb)
  have hfin : (⟨xs.idxOf a, hlt a ha⟩ : Fin xs.length) = ⟨xs.idxOf b, hlt b hb⟩ :=
    Fin.ext hi
  exact hget₁.symm.trans ((congrArg xs.get hfin).trans hget₂)

private theorem complete_of_idx_lt (xs : List ℕ) (a b : ℕ) (h : xs.idxOf a < xs.idxOf b) :
    hoComplete xs a b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases ha : a = x
    · subst a
      have hb : b ≠ x := fun he => by subst b; exact (Nat.lt_irrefl _) h
      simp [hoComplete, hb]
    · by_cases hb : b = x
      · subst b
        simp at h
      · simp only [List.idxOf_cons, beq_iff_eq, Ne.symm ha, Ne.symm hb, ite_false, Nat.add_lt_add_iff_right]
          at h
        simpa [hoComplete, ha, hb] using ih h

private theorem rankAvoids {a b c d : ℕ} (hab : rank a < rank b) (hbc : rank b < rank c)
    (hcd : rank c < rank d) (h₁ : a + c = 2*b) (h₂ : b + d = 2*c) : False := by
  let n := a+b+c+d+1
  have htime (x : ℕ) (hx : x+1 ≤ n) := rank_eq_at hx
  rw [htime a (by unfold n; omega), htime b (by unfold n; omega)] at hab
  rw [htime b (by unfold n; omega), htime c (by unfold n; omega)] at hbc
  rw [htime c (by unfold n; omega), htime d (by unfold n; omega)] at hcd
  exact prefix_safe n _ _ _ _ h₁ h₂ (complete_of_idx_lt _ _ _ hab)
    (complete_of_idx_lt _ _ _ hbc) (complete_of_idx_lt _ _ _ hcd)

private def positiveShift : ℕ ≃ {n : ℕ // 0 < n} where
  toFun n := ⟨n+1, by omega⟩
  invFun n := n.val-1
  left_inv n := by simp
  right_inv n := Subtype.ext (by change n.val - 1 + 1 = n.val; have := n.property; omega)

theorem wishpool_solution : wishpool_target_prop := by
  let r := Equiv.ofInjective rank rank_injective
  let _ : Infinite (Set.range rank) := Infinite.of_injective r r.injective
  let o := Nat.Subtype.orderIsoOfNat (Set.range rank)
  let e := o.toEquiv.trans r.symm
  have he (i : ℕ) : rank (e i) = (o i).val :=
    congrArg Subtype.val (r.apply_symm_apply (o i))
  have hmono : StrictMono (rank ∘ e) := by
    intro i j hij
    change rank (e i) < rank (e j)
    rw [he, he]
    exact o.strictMono hij
  refine ⟨e.trans positiveShift, ?_⟩
  intro i j k l hij hjk hkl
  rintro ⟨δ, -, h₁, h₂, h₃⟩
  change ((e j + 1 : ℕ) : ℤ) = ((e i + 1 : ℕ) : ℤ) + δ at h₁
  change ((e k + 1 : ℕ) : ℤ) = ((e j + 1 : ℕ) : ℤ) + δ at h₂
  change ((e l + 1 : ℕ) : ℤ) = ((e k + 1 : ℕ) : ℤ) + δ at h₃
  exact rankAvoids (hmono hij) (hmono hjk) (hmono hkl) (by omega) (by omega)
