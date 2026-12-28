module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.System

/-! # Absorbing endpoint attenuation into the mixed coefficients -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign.Partition

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open Band.Path
open Classical

variable {Ω S T : Finset Site} {p : Node Ω → ℝ}

def common (S T : Finset Site) (p : Node Ω → ℝ) (x : ↥Ω) : ℝ :=
  if x.val ∈ S ∪ T then 1 else p (0,x)

theorem common_bound (hp : Legal S T p) (x : ↥Ω) :
    common S T p x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold common
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hp.bound _

def reduced (M : Model Ω S T) (hp : Legal S T p) : Model Ω S T where
  owner := M.owner
  left := M.left
  right := M.right
  inside := M.inside
  coeff i x := if x.val ∈ S ∪ T then M.coeff i x * p (i, M.owner i x) else 1
  bound i x := by
    split
    · exact ⟨mul_nonneg (M.bound i x).1 (hp.bound _).1,
        (mul_le_of_le_one_right (M.bound i x).1 (hp.bound _).2).trans (M.bound i x).2⟩
    · exact ⟨zero_le_one, le_rfl⟩
  unit _ _ hx := ite_eq_right hx

variable (M : Model Ω S T)

theorem coefficient_eq (hp : Legal S T p) (i : Fin 2) (x : ↥Ω) :
    (reduced M hp).coeff i x * common S T p (M.owner i x) =
      M.coeff i x * p (i, M.owner i x) := by
  by_cases h : x.val ∈ S ∪ T
  · have he : (M.owner i x).val ∈ S ∪ T := by
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ (M.left i _ h)
      · exact Finset.mem_union_right _ (M.right i _ h)
    simp only [reduced, common, ite_eq_left h, ite_eq_left he, mul_one]
  · simp only [reduced, common, ite_eq_right h, M.unit i _ h, M.inside i _ h,
      hp.same x h 0 i]

theorem coupling_eq (hp : Legal S T p) (i : Fin 2) (e : ↥(XY.Current.internalBonds Ω)) :
    (reduced M hp).coupling (common S T p) i e =
      M.base i e * p (i, M.start i e) * p (i, M.stop i e) := by
  let x := Angle.start Ω e
  let y := Angle.stop Ω e
  by_cases h : x.val ∈ S ∪ T ∧ y.val ∈ S ∪ T
  · have hz (N : Model Ω S T) : N.base i e = 0 := ite_eq_left h
    rw [Model.coupling, hz, hz, zero_mul, zero_mul, zero_mul, zero_mul]
  have h₁ := coefficient_eq M hp i x
  have h₂ := coefficient_eq M hp i y
  rw [Model.coupling]
  have hb (N : Model Ω S T) : N.base i e = betaChi * N.coeff i x * N.coeff i y :=
    ite_eq_right h
  rw [hb, hb]
  change _ * common S T p (M.owner i x) * common S T p (M.owner i y) =
    _ * p (i, M.owner i x) * p (i, M.owner i y)
  calc
    _ = betaChi * ((reduced M hp).coeff i x * common S T p (M.owner i x)) *
        ((reduced M hp).coeff i y * common S T p (M.owner i y)) := by ring
    _ = _ := by rw [h₁, h₂]; ring

theorem angle_eq (S T : Finset Site) (u : Pattern 2 Ω) (i : Fin 2) (x : ↥Ω) :
    angle S T u (i,x) = radius (Model.amplitude S T i u) x := by
  by_cases h : x.val ∈ S ∪ T
  · simp [angle, Model.amplitude, radius, h]
  fin_cases i
  · rw [angle, ite_eq_right h]
    symm
    change Real.sqrt ((Model.amplitude S T 0 u) x).val = _
    simp only [Model.amplitude, ite_eq_right h]
    exact radius_squaredField u x
  · rw [angle, ite_eq_right h]
    symm
    change Real.sqrt ((Model.amplitude S T 1 u) x).val = _
    simp only [Model.amplitude, ite_eq_right h, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact radius_otherField u x

def input (S T : Finset Site) (p : Node Ω → ℝ) (u : Pattern 2 Ω) : Node Ω → ℝ :=
  fun x => p x * angle S T u x

theorem rates_eq (hp : Legal S T p) (u : Pattern 2 Ω) (i : Fin 2)
    (e : ↥(XY.Current.internalBonds Ω)) :
    (graph M).rates (rate M) (input S T p u) (i,e) =
      bondStrength (M.start i) (M.stop i) ((reduced M hp).coupling (common S T p) i)
        (Model.amplitude S T i u) e := by
  simp only [Network.rates, graph, rate, input, angle_eq, bondStrength, coupling_eq]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign.Partition
end
