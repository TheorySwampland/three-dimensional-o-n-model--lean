module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shell.Tally
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Place

/-! The centered limb on the magnetic side uses the unit of its own point. The template limb carries one additional inward step before the same boundary measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shell

open Filter Network MeasureTheory
open Network.Flow (Frame Wide Symbol Weight)
open Fold.Time
open Real (exp log)
open scoped Topology

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables} {δ : ℝ} {b : P → ℝ}
    {Y : F.Quantity o P}

open Network.Flow (Family Rooted Hulled Motor Tuning Sphere)
open QFTInfra.Foundation (Point radius)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {N : Tuning κ} {M : Motor F N r o}

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def touch (h : Located δ M) : Timed F (Time.discount F δ) (tax δ (rootHeight F)) M.touch := by
  refine Timed.weigh ?_ (M.soft.pull (fun _ => ()) measurable_const)
    (Symbol.pull_one M.soft_weight _ _)
  refine Timed.added ?_
  rintro (_ | c | i)
  · exact (h.margin.halo N h.cell M.density_weight M.zeroth M.zeroth_weight).scale
      (F.rest r) (fun _ => 1) measurable_const
  · have hm := h.close.pull (fun p : Rooted × Fin r => (.inr c,(p.1.2.2,p.2)))
      (measurable_const.prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    refine Timed.scale ?_ (F.rest r) (fun _ => -1) measurable_const
    exact tally h.margin (Flat.atRoot hm h.margin)
      (measurable_tax (measurable_rootHeight F)) (fun _ => Real.exp_pos _) false 0
      (F.read o (F.husk N) (F.measurable_husk N)) F.remain M.zeroth M.zeroth_weight
      (f := fun p : Rooted × Fin r => (p.1.1,(p.1.2.1,c)))
      ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_const))
      (Symbol.pull_one M.near_weight _ _)
  · have ht := h.close.pull (fun q : κ × (Fin 2 × Fin r) => (.inl q.1,q.2)) .of_discrete
    have he := (Flat.act ht M.dual M.dual_weight (Symbol.pull_one M.near_weight _ _)).charge rfl
    have hm := he.pull (fun p : Rooted × Fin r => (i,(p.1.2.2,p.2)))
      (measurable_const.prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    refine Timed.scale ?_ (F.rest r) (fun _ => 1) measurable_const
    exact tally h.margin (Flat.atRoot hm h.margin)
      (measurable_tax (measurable_rootHeight F)) (fun _ => Real.exp_pos _) false 1
      (F.read o (F.stem N i) (F.measurable_stem N i)) F.remain M.first M.first_weight
      (f := Prod.fst) measurable_fst rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shell
end
