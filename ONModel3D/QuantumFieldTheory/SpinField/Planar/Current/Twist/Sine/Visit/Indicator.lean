module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Mono

/-! Rewards for the endpoint and for the first entrance recover the
ordinary mass and touch recursions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

def reached (B : V → Finset V) (P : Finset V) : Finset V :=
  Finset.univ.filter fun z => ∃ x ∈ P, x ∈ B z

def seen (B : V → Finset V) (z : V) : Reward V :=
  fun P _ => if z ∈ reached B P then 1 else 0

def located (S : Finset V) : Reward V :=
  fun _ y => if y ∈ S then 1 else 0

theorem mem_reached {B : V → Finset V} {P : Finset V} {z : V} :
    z ∈ reached B P ↔ ∃ x ∈ P, x ∈ B z := by simp [reached]

theorem reached_mono (B : V → Finset V) {P Q : Finset V} (h : P ⊆ Q) :
    reached B P ⊆ reached B Q := by
  intro z hz
  obtain ⟨x,hx,he⟩ := mem_reached.mp hz
  exact mem_reached.mpr ⟨x,h hx,he⟩

theorem reached_insert {B : V → Finset V} {P : Finset V} {z x : V} :
    z ∈ reached B (insert x P) ↔ x ∈ B z ∨ z ∈ reached B P := by
  simp [mem_reached]

theorem step_ext {F G : V → Reading V} {q : V → ℝ} (hq : 0 ≤ q)
    (he : ∀ y r, 0 ≤ r → F y r = G y r) (x : V) :
    step R.base F x q = step R.base G x q :=
  le_antisymm (step_mono _ hq (fun y r hr _ => (he y r hr).le) x)
    (step_mono _ hq (fun y r hr _ => (he y r hr).ge) x)

variable {q : V → ℝ}

theorem value_located (S : Finset V) (n : ℕ) (P : Finset V) (x : V) (hq : 0 ≤ q) :
    value R n P x (located S) q = Row.mass R S x q := by
  induction n generalizing P x q with
  | zero =>
    rw [value_zero,Row.mass_eq]
    simp [located,ite_mul]
  | succ n ih =>
    rw [value_succ,Row.mass_step R S hq]
    refine congrArg₂ (· + ·) ?_ (step_ext R hq (fun y _ hr => ih _ y hr) x)
    simp [located,ite_mul]

theorem value_one (n : ℕ) (P : Finset V) (x : V) (hq : 0 ≤ q) :
    value R n P x 1 q = R.M x q := by
  have he : (1 : Reward V) = located Finset.univ := by ext; simp [located]
  rw [he,value_located R _ _ _ _ hq,Row.mass_eq,Row.total R hq]

theorem value_seen (B : V → Finset V) (z : V) (n : ℕ) (P : Finset V) (x : V)
    (hq : 0 ≤ q) (hz : z ∉ reached B P) :
    value R n P x (seen B z) q = Row.touch R (B z) n x q := by
  induction n generalizing P x q with
  | zero => simp [value_zero,seen,hz,Row.touch]
  | succ n ih =>
    by_cases hx : x ∈ B z
    · rw [Row.touch_in R n hx,← value_one R (n+1) P x hq]
      have he (T : Finset V) (ht : insert x P ⊆ T) (y : V) :
          seen B z T y = (1 : Reward V) T y :=
        ite_eq_left (mem_reached.mpr ⟨x,ht (Finset.mem_insert_self ..),hx⟩)
      exact le_antisymm (mono_succ _ _ _ hq fun T ht y => (he T ht y).le)
        (mono_succ _ _ _ hq fun T ht y => (he T ht y).ge)
    have hz' : z ∉ reached B (insert x P) := mt reached_insert.mp (not_or.mpr ⟨hx,hz⟩)
    rw [value_succ,Row.touch_out R n hx]
    simp only [seen,ite_eq_right hz',zero_mul,zero_add]
    exact step_ext R hq (fun y _ hr => ih _ y hr hz') x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end
