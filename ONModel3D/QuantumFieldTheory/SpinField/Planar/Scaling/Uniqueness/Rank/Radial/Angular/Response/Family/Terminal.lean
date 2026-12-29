module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Seeded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Center

/-! The measured response determines the sign at every dipole and detects
a neutral terminal vector through the initial angular cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family

open Critical Critical.Interaction Filter
open Stress.Insertion.Radial (Good)
open Thermal.Dose.Leg (Magnetic)
open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum plain)
open Thermal.Dose.Neutral.Fourier (Label cosine)
open Wall.Read.Word (Detected PairPositive)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} [l.NeBot] {A : Data ι}
    {K : Kernel 2} {Δ : ℝ} {x : Magnetic K Δ}

theorem terminal (h : Source l A x) (p : Profile K Δ) (hu : Δ ≤ 3/4)
    (hΩ : ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1)
    (hn : x ∈ neutral K Δ) (hc : ⟪x,vacuum K Δ⟫_ℝ = 0) :
    Detected x ∧ PairPositive x := by
  have hd : Thermal.Dose.Neutral.Dual (Double.generated (Initial.roots K Δ))
      (Double.wedge (vacuum K Δ) x) :=
    (Double.generates _).test _ fun _ hz => Thermal.Infrared.Moving.Seed.root h p hu hz
  have hp := (Initial.seeded p.geometry).positive hΩ hc hd
  refine ⟨hp.vanish p.geometry hn hc,?_⟩
  intro z hz
  have hq : Thermal.Dose.Neutral.Fourier.charge ![true,false] = 0 := by decide
  let a : Label 0 := ⟨z,hz,![true,false],hq⟩
  have ha : a.read K Δ = plain K Δ z := by
    change cosine K Δ z ![true,false] = _
    rw [Thermal.Dose.Neutral.Fourier.two hq,Fin.sum_univ_two]
    rfl
  exact ha ▸ hp.word 0 a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family
end
