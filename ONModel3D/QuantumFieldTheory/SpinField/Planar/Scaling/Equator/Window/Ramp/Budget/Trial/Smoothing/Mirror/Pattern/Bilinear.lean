module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Collapse

/-! Apply the one-end restoration twice. The common bound needs
only the four possible products of the two anchor modes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

abbrev Kernel (V : Type) := (V → Bool) → (V → Bool) → Test V

variable {V : Type} [Fintype V] [DecidableEq V]
    {S T K L K' L' : Finset V} {F G X Y : Test V} {c d : V} {A : ℝ}

def reroute (f g h k : V → V) (P : Kernel V) : Kernel V :=
  fun u v => route h k (P (u ∘ f) (v ∘ g))

def against (P : Kernel V) (G : Test V) : Test V := fun u v => score (P u v) G

def test (P : Kernel V) (F G : Test V) : ℝ :=
  ∑ u, ∑ v, ∑ w, ∑ z, F u v * G w z * P u v w z

def dual (P : Kernel V) : Kernel V := fun w z u v => P u v w z

theorem test_score (P : Kernel V) (F G : Test V) :
    test P F G = score (against P G) F := by
  simp only [test,score,against,Finset.mul_sum,mul_assoc]

theorem test_dual (P : Kernel V) (F G : Test V) :
    test P F G = score (against (dual P) F) G := by
  rw [← test_score]
  unfold test dual
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext v
    rw [Finset.sum_comm]
    arg 2; ext w
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    congrArg (· * P u v w z) (mul_comm _ _)


def Corners (S T : Finset V) (c d : V) (P : Kernel V) (X Y : Test V) (A : ℝ) : Prop :=
  ∀ (f g h k : V → V), (∀ i ∈ S, f i ∈ S) → (∀ i ∈ S, g i ∈ S) →
    (∀ i ∈ T, h i ∈ T) → (∀ i ∈ T, k i ∈ T) → ∀ p q : Bool,
      |test (reroute f g h k P) (mode c p) (mode d q)| ≤
        A * weight (route f g X) * weight (route h k Y)

theorem Corners.bound {P : Kernel V} (h : Corners S T c d P X Y A)
    (hc : c ∈ S) (hd : d ∈ T) (hA : 0 ≤ A)
    (hx : ∀ u v, 0 ≤ X u v) (hy : ∀ u v, 0 ≤ Y u v)
    (hF : Reads K L F) (he : Symmetric F) (hG : Reads K' L' G) (he' : Symmetric G) :
    |test P F G| ≤ A * ((4:ℝ)^(K.card+L.card+1) * mean F * weight X) *
      ((4:ℝ)^(K'.card+L'.card+1) * mean G * weight Y) := by
  let B := (4:ℝ)^(K'.card+L'.card+1) * mean G * weight Y
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by positivity) (mean_nonneg _)) (weight_nonneg hy)
  rw [test_score,mul_right_comm A]
  refine Holds.bound (c := c) ?_ hc (mul_nonneg hA hB) hx hF he
  intro f g hf hg p

  let Q := reroute f g id id P
  have hu : Holds T d (against (dual Q) (mode c p)) Y (A * weight (route f g X)) := by
    intro m n hm hn q
    have hv := h f g m n hf hg hm hn p q
    rw [test_dual] at hv
    exact hv
  have hw := hu.bound hd (mul_nonneg hA (weight_nonneg (X := route f g X)
    (fun _ _ => hx _ _))) hy hG he'
  rw [← test_dual,test_score,mul_right_comm A] at hw
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
end
