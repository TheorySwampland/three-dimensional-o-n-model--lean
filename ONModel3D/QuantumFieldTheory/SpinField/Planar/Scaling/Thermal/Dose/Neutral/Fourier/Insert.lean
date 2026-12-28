module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Compression

/-! Insert the two distinguished legs into the other neutral
legs. This order uses only a dipole vacuum coefficient. The
full mixed word fixes the fourth entry of the matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Leg (Magnetic Geometry)
open Uniqueness.Rank.Radial hiding step
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {m k : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : FieldLaw 2} {μ : Spectrum}

namespace Cut

variable {a : Label (k+1)} (c : Cut a)
    (J : E →ₗᵢ[ℝ] Magnetic K Δ) {C : ProperCone ℝ E}

def mass := ⟪Dipole.vacuum K Δ,c.mixed K Δ⟫_ℝ

def entry : MatrixElement E
  | none, none => c.pair.mean K Δ
  | none, some _ => c.mass (K := K) (Δ := Δ)
  | some x, none => ⟪J x,c.pair.read K Δ⟫_ℝ
  | some x, some _ => ⟪J x,c.mixed K Δ⟫_ℝ

variable [FiniteDimensional ℝ E]

theorem entry_eq :
    c.entry J = Replica.joined (Label.project J 0 c.pair) (Label.project J (k+1) a)
      (Label.project J (k+1) c.other) (c.pair.mean K Δ) (c.mass (K := K) (Δ := Δ)) := by
  funext x y
  cases x <;> cases y
  · rfl
  · rfl
  · exact (Label.project_test J _ c.pair).symm
  simp only [entry,Replica.joined,c.mixed_eq,real_inner_smul_right,inner_add_right,Label.project_test]
  ring

def Trial (C : ProperCone ℝ E) : Prop :=
  Nonempty (Replica.Insert C (Label.project J k c.rest) (Label.project J 0 c.pair)
    (Label.project J (k+1) a) (Label.project J (k+1) c.other) (c.pair.mean K Δ)
    (c.mass (K := K) (Δ := Δ)))

theorem step (h : Geometry K Δ) (ht : c.Trial J C)
    (hs : ∀ n (y : Label n), Label.project J n y ∈ C)
    {x : E} (hx : Dual C x) (hr : ⟪x,Label.project J k c.rest⟫_ℝ = 0)
    (hp : ⟪x,Label.project J 0 c.pair⟫_ℝ = 0) :
    ⟪x,Label.project J (k+1) a⟫_ℝ = 0 := by
  obtain ⟨W⟩ := ht
  have he := hx.linear hr (W.insert (hs _ c.rest))
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,hp,mul_zero,sub_zero,
    inner_add_right] at he
  have hn := (mul_eq_zero.mp he).resolve_left (half_pos (mean_pos h c.pair)).ne'
  exact le_antisymm (by linarith only [hn,hx _ (hs _ c.other)]) (hx _ (hs _ a))

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier
end
