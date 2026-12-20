module

public import ONModel3D.StatisticalMechanics.Directional.Posterior

/-! Continuity of the conditional means, including the dependence on
a newly pinned spin. See ising-ii/random.md, lines 95–112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

variable {N : ℕ+} {β : ℝ} (M : Channel N β)

theorem continuous_normal (U : Finset Site) (z : M.Record) :
    Continuous (Function.uncurry (M.normal U z)) := by
  change Continuous (fun p : Boundary N × SpinConfiguration N => prior U p.2 (M.factor U z p.1))
  refine continuous_prior U (σ := Prod.snd)
    (F := fun p : Boundary N × SpinConfiguration N => M.factor U z p.1) continuous_snd ?_
  have hc : Continuous (fun p : (Boundary N × SpinConfiguration N) × SpinConfiguration N =>
      (p.1.1, p.2)) := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  change Continuous (fun p : (Boundary N × SpinConfiguration N) × SpinConfiguration N =>
    M.factor U z p.1.1 p.2)
  simpa only [Function.uncurry] using (M.factor_joint U z).comp' hc

theorem continuous_mean (U : Finset Site) (z : M.Record) {F : SpinConfiguration N → ℝ}
    (hf : Continuous F) :
    Continuous (fun p : Boundary N × SpinConfiguration N => M.mean U z p.1 p.2 F) := by
  have hn := continuous_prior U (N := N) (σ := Prod.snd) continuous_snd
    (F := fun (p : Boundary N × SpinConfiguration N) τ => M.factor U z p.1 τ * F τ)
    (((M.factor_joint U z).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (hf.comp continuous_snd))
  exact hn.div (M.continuous_normal U z) fun p => (M.normal_pos U z p.1 p.2).ne'

theorem continuous_pinned (U : Finset Site) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) (i : Site) {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    Continuous (fun s => M.mean (U.erase i) z (pin b i s) (Function.update σ i s) F) := by
  have hp : Continuous (pin b i) :=
    (continuous_pin (N := N) i).comp ((continuous_const (y := b)).prodMk continuous_id)
  have hu : Continuous (fun s : Spin N => Function.update σ i s) :=
    (continuous_update (A := fun _ : Site => Spin N) i).comp
      ((continuous_const (y := σ)).prodMk continuous_id)
  have hc := (M.continuous_mean (U.erase i) z hf).comp' (hp.prodMk hu)
  exact hc

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
