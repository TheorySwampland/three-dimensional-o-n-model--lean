module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift

/-! Linear extension across the same physical basis commutes with the fixed-depth limit at every displaced visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Filter Finset Reference Critical NonGaussian
open Letter.Packet.Field (Model)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Chain.Scale.Report.Gain.Carrier.Contact (Follows Words model_positive follows_word)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Reading (positive Hilbert)
open Actual
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {ν : Collision.State} {L : LatticeFamily} {p : RealTest}
    (z : Stationary v) (hν : IsFreeBoundaryState betaChi ν)
    (hL : IsRawField L) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p)
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {κ : ℝ} {hκ : 0 < κ}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → Modes v → Reverse.Row A (S s)}
    (P : Potential.Profile v g w Z z.coordinates.detector hκ r f S χ)

local notation "B" => z.setup.orthonormalBasis

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

include hν hL hp hQ

theorem moving (d : Potential.Directions P B) {l : Filter ℕ} (hl : l ≤ g) (j : ℤ)
    {y : Modes v} {u : ℕ → Modes v} (hu : Tendsto u l (𝓝 y))
    (N : ℕ) (x : Recovery.Letter.Word A N) :
    Tendsto (fun s =>
      let t := move j s
      Potential.Center.observe (positive (P.lower t (P.R t)) hκ) N
        (d.field t 0 0 (P.R t) (u s)) x) l
      (𝓝 (Potential.Center.observe (model_positive v) N
        (z.setup.potential ((B).toBasis.equivFunL y)).val x)) := by
  have ht := (Reserve.move P.axis.speed P.axis.reserve j).mono_left hl
  have hf (i : Fin z.rank) :
      Tendsto (fun s =>
        let t := move j s
        Potential.Center.observe (positive (P.lower t (P.R t)) hκ) N
          (d.field t 0 0 (P.R t) (B i)) x) l
        (𝓝 (Potential.Center.observe (model_positive v) N
          (z.setup.potential ((B).toBasis.equivFunL (B i))).val x)) := by
    refine ((panel z hν hL hp hQ P (B i) N x).comp ht).congr' ?_
    filter_upwards [ht.eventually (Potential.Center.initial (d.solved i))] with s hs
    simp only [Function.comp_apply,Potential.Directions.field_basis,hs 0 _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))]
  have hlim := tendsto_finsetSum univ fun i _ => ((tendsto_const_nhds (x := B i)).inner
    (𝕜 := ℝ) hu).mul (hf i)
  have he : ∑ i, ⟪B i,y⟫ • (z.setup.potential ((B).toBasis.equivFunL (B i))).val =
      (z.setup.potential ((B).toBasis.equivFunL y)).val := by
    have hb (i k : Fin z.rank) : (B).toBasis.equivFunL (B i) k = if i = k then (1:ℝ) else 0 := by
      change (B).toBasis.repr ((B).toBasis i) k = _
      rw [Module.Basis.repr_self,Finsupp.single_apply]
    simp only [z.setup.potential_eq,map_sum,map_smul,Submodule.coe_sum,
      Submodule.coe_smul_of_tower,hb,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show (B).toBasis.equivFunL y i = ⟪B i,y⟫ from (B).repr_apply_apply y i]
  have hs (s : ℕ) (u : Modes v) : ∑ i, ⟪B i,u⟫ • d.field s 0 0 (P.R s) (B i) =
      d.field s 0 0 (P.R s) u := by
    have hu' : ∑ i, ⟪B i,u⟫ • B i = u := by
      simpa only [(B).repr_apply_apply] using (B).sum_repr u
    simpa only [map_sum,map_smul] using congrArg (d.field s 0 0 (P.R s)) hu'
  rw [← he]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine hlim.congr ?_
  intro s
  dsimp only
  rw [← hs]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
