module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Frame.Restrict

/-! Free probes have a fixed finite support. Joint continuity in the
bare kernel allows the two-point entries to move during exhaustion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

theorem continuous_probe (w : Dose) : Continuous (probe w) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (Probe.continuous_single i)

theorem continuous_cost (w : Dose) (A : Finset (Site × Site)) (K t : ℝ) :
    Continuous (Function.uncurry fun G => cost G w A K t) := by
  have hp (i j : Site) : Continuous (fun x : (Site → Site → ℝ) × Sample Site =>
      Response.physicalPair (x.1 i j) i j x.2) := by
    have he : Continuous (fun x : (Site → Site → ℝ) × Sample Site => (x.1 i j, x.2)) := by
      fun_prop
    simpa only [Function.comp_def, Function.uncurry] using
      (continuous_physicalPair_param i j).comp he
  unfold Function.uncurry cost
  apply continuous_const.mul
  refine (continuous_const.mul (continuous_finsetSum _ fun ij _ => ?_)).add
    (continuous_const.mul (continuous_finsetSum _ fun a _ => ?_))
  · exact continuous_const.mul (hp ij.1 ij.2)
  · exact continuous_const.mul ((continuous_triple a.1 a.2.1 a.2.2).comp continuous_snd)

theorem continuous_cost_fixed (G : Site → Site → ℝ) (w : Dose) (A : Finset (Site × Site))
    (K t : ℝ) : Continuous (cost G w A K t) := by
  have he : Continuous (fun s : Sample Site => (G, s)) := continuous_const.prodMk continuous_id
  simpa only [Function.comp_def, Function.uncurry] using (continuous_cost w A K t).comp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
