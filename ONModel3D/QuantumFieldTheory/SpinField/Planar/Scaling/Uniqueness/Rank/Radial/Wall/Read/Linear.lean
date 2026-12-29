module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Packet

/-! Test the realized state on a finite combination of separated magnetic
windows. The continuum estimate keeps the same constant as the bound
on the physical lattice responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Stress.Shear.Net.Window (Atom reflected radial interior_of_valid radial_eq)

def atom (w : Word) : Atom := ⟨w.block,interior_of_valid w.valid⟩

def answer (hm : Collision.HasProducts (normalizedLaw Q)) (Δ : ℝ) (w : ι → Word) (c : ι → ℝ) :=
  ∑ i, c i • pull Q (reflected hm Δ 0 quarter (atom (w i)))

theorem answer_row (hm : Collision.HasProducts (normalizedLaw Q)) (Δ : ℝ)
    (w : ι → Word) (c : ι → ℝ) :
    RealizesRow (Dual.remote Δ (row Q (Table.ofWords w c))) (answer hm Δ w c) := by
  let F (i : ι) := pull Q (reflected hm Δ 0 quarter (atom (w i)))
  let Y (i : ι) := (Dual.remote Δ (block Q (w i).block)).apply
  have hF (i : ι) : (F i : Field 2 → ℝ) =ᵐ[Q.toMeasure] Y i :=
    reflected_value hm (atom (w i)) Δ
  have hs : ⇑(answer hm Δ w c) =ᵐ[Q.toMeasure] ∑ i, c i • Y i := by
    refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => ?_)
    exact (Lp.coeFn_smul (c i) (F i)).trans ((hF i).mono fun ω hω =>
      congrArg ((c i) • ·) hω)
  refine hs.trans (.of_forall fun ω => ?_)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

variable {v : Magnetic Q} {V : space Q Δ} {hm : Collision.HasProducts (normalizedLaw Q)}
    {ρ K : ℝ}

theorem Represents.readout (h : Represents Q Δ v V hm)
    (hc : (magneticExtension (normalizedKernel Q)).IsConformal (fun _ => Δ))
    (w : ι → Word) (c : ι → ℝ) :
    ⟪v,answer hm Δ w c⟫_ℝ = ⟪V,value Q Δ (Table.ofWords w c)⟫_ℝ := by
  rw [answer,value,Table.vector_ofWords,inner_sum,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right,real_inner_smul_right,h (atom (w i)),
    radial_eq hc (show (atom (w i)).val.valid from (w i).valid)]
  rfl

theorem Represents.estimate (h : Represents Q Δ v V hm)
    (hw : WardMoments (normalizedLaw Q))
    (hk : RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q))
    (hg : Thermal.Dose.Leg.Geometry (normalizedKernel Q) Δ)
    (hb : Dual.Bounded Q Δ ρ K v)
    (hs : s.val ≤ 1) (w : ι → Word) (c : ι → ℝ) :
    let x := value Q Δ (Table.ofWords w c)
    |⟪V,x⟫_ℝ| ≤ K * (s.val/8)^(-ρ) *
      ‖flow (magneticExtension (normalizedKernel Q)) Δ s.val x‖ := by
  have ha := Table.ofWords_valid w c
  have ht := hb s hs _ (inside Q ha) (square hw _) _ (answer_row hm Δ w c)
  rw [h.readout hg.conformal,size hw hk hg.conformal hg.bounded ha hs,
    Real.sqrt_sq (norm_nonneg _)] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
