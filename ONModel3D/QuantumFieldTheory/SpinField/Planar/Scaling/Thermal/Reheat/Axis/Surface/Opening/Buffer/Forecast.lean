module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Forecast.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Read

/-! Equality of two matrix elements bounds the prediction error
on the exterior of all four thermal holes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Finset UniqueCFT.Entropy
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (block block_union data)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Hole.Layer (Region cut holes separated patch cut_union eventually_fits)
open Equator.Contact.Outer.Multiply.Magnetic (op)
open scoped ComplexInnerProductSpace
open scoped Topology


variable (β : ℕ → Band) {U : Ultrafilter ℕ} {V : Ultrafilter Index}

private theorem wave_act (d : ℕ → Reading) (p : Index) :
    (Ultra.act (Reading.multiplier d) (state β)).val p =
      Recovery.Plane.Hole.Project.read (row β p) (Patch.total p) ((d p.1).wave p) := by
  rw [Ultra.act_apply]
  ext x
  change (Reading.rowMultiplier d p ((state β).val p)).ofLp x = _
  rw [Reading.rowMultiplier, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal,
    Recovery.Plane.Hole.Project.read_apply, Complex.ofReal_mul]
  rfl

/-- A bounded predictor on the exterior digits of one row. -/
def Predict (b : Band) (d : Reading) (A : Finset Sweep.Site) (p : Index) (δ : ℝ) : Prop :=
  ∃ g : UniqueCFT.Entropy.Pattern (Patch.total p \ block p.2.2 A) → ℝ,
    (∀ x, |g x| ≤ 1) ∧
    (∑ x : UniqueCFT.Entropy.Pattern (Patch.total p),
      UniqueCFT.Entropy.weight (data (sample b p.2.1)) x *
        (d.wave p x - g (Wave.rest (block p.2.2 A) x)) ^ 2) ≤ δ

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Y Z : ι → Region)

/-- Uniform cost of all the conditional resamplings. -/
def Priced (V : Ultrafilter Index) : Prop :=
  ∃ C : ℝ, ∀ᶠ p : Index in V, (cut Y Z p).price (row β p) univ ≤ C

theorem predict (hv : (V : Filter Index) ≤ mesh U) (hd : ∀ᶠ i in U, separated Y Z i)
    (hc : Priced β Y Z V) (d : ℕ → Reading)
    (he : let T := Ultra.operator V (joint β Y Z univ)
          let Ω := Ultra.vector V (state β)
          ⟪op V d Ω, T (op V d Ω)⟫ = ⟪op V (fun i => (d i).sq) Ω, T Ω⟫) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ p : Index in V, Predict (β p.1) (d p.1) (holes Y univ p.1) p δ := by
  obtain ⟨C, hC⟩ := hc
  let u (a : ℕ → Reading) := Ultra.act (Reading.multiplier a) (state β)
  have h₁ := Ultra.matrix_element V (joint β Y Z univ) (u fun i => (d i).sq) (state β)
  have h₂ := Ultra.matrix_element V (joint β Y Z univ) (u d) (u d)
  dsimp only [op] at he
  simp only [Ultra.operator_vector V (Reading.multiplier d),
    Ultra.operator_vector V (Reading.multiplier (fun i => (d i).sq))] at he
  rw [← he] at h₁
  have h := Recovery.Plane.Hole.Forecast.limit (row β) (cut Y Z) univ
    (fun p => (d p.1).wave p) (fun p => (d p.1).abs_wave_le_one p) hC
    (l := (V : Filter Index)) (by
      refine h₁.congr fun p => ?_
      dsimp only [u]
      rw [wave_act, show (d p.1).sq.wave p = fun x => (d p.1).wave p x ^ 2 from
        funext ((d p.1).wave_sq p)]
      rfl) (by
      refine h₂.congr fun p => ?_
      dsimp only [u]
      rw [wave_act]
      rfl)
  intro δ hδ
  filter_upwards [h.eventually_le_const hδ, (eventually_fits Y Z hd).filter_mono hv]
    with p hp hf
  unfold Predict
  rw [← cut_union hf univ]
  exact ⟨_, Recovery.Plane.Hole.Forecast.forecast_le (row β p)
    (Recovery.Plane.Hole.Assembly.fit univ (cut Y Z p).hy) ((d p.1).abs_wave_le_one p), hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer
end
