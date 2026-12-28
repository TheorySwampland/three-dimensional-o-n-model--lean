module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Simulate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

/-!
# Prediction of the inner wall by a white outer annulus
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White

open Critical NonGaussian MeasureTheory ProbabilityTheory InformationTheory StatisticalMechanics
open Scaling.Equator.Window
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r t : ℕ}

open Filter
namespace Predict

def panelCost (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ)
    (Y : Ramp.Panel) : ℝ≥0∞ :=
  cost ν r (Gaussian.law (Coord Y)) (noisy (boxSum ν (2*r)) Y)

theorem panelCost_le (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    {Y : Ramp.Panel} (hs : Y.support ⊆ band r) :
    panelCost ν r Y ≤ Layer.info r (2*r) ν := by
  have he := (vector_dependsOn (boxSum ν (2*r)) Y).mono (show (Y.support : Set Site) ⊆
    (box (2*r-1) : Set Site)ᶜ from fun _ hi => (Finset.mem_sdiff.mp (hs hi)).2)
  have hk : Measurable (fun p : Gaussian.Table (Coord Y) × Gaussian.Table (Coord Y) =>
      p.2 + p.1) := measurable_snd.add measurable_fst
  exact cost_le hν (by omega : r < 2*r) (Gaussian.law (Coord Y))
    (continuous_vector (boxSum ν (2*r)) Y).measurable he hk

theorem fee_le (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    {T : Ramp.Table ν} (hf : Ramp.White.PanelFee ν (boxSum ν (2*r)) T)
    {Y : Ramp.Panel} (hs : Y.support ⊆ band r) :
    UniqueCFT.Entropy.cmi T.H (Ramp.truth (box r)) (Ramp.truth ∅) Y.read ≤
      (panelCost ν r Y).toReal := by
  have he : klDiv ((Ramp.White.law ν (boxSum ν (2*r))).map
      (fun p => (collect Y p, LayerBridge.Exterior.read (box r) p.1)))
      (((Ramp.White.law ν (boxSum ν (2*r))).map (collect Y)).prod
        (ν.toMeasure.map (LayerBridge.Exterior.read (box r)))) = panelCost ν r Y := by
    rw [report_joint, report_map]
    rfl
  have hn : panelCost ν r Y ≠ ⊤ := ne_top_of_le_ne_top
    (Layer.Information.info_integral hν (by omega : r < 2*r)).1 (panelCost_le hν hr hs)
  rw [← he]
  exact hf (box r) Y (fun hh => hn (he.symm.trans hh))

theorem of_panel (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    {M d : ℝ} (hM : 0 < M) {Y : Ramp.Panel} (hY : Y.Fits (band r) M)
    (hc : (Layer.info r (2*r) ν).toReal ≤ (panelCost ν r Y).toReal + d^4/8)
    {X : Observable} (hm : Measurable X) (hs : DependsOn X (box r : Set Site))
    (hb : ∀ σ, |X σ| ≤ 1) :
    ∃ q : Gaussian.Table (Index r) → ℝ, Gap.Report.Test q 1 ∧
      (∫ σ, |wall (2*r) X σ - value ν (strength M) r q σ|^2 ∂ν.toMeasure) ≤ d^2 := by
  have he := (vector_dependsOn (boxSum ν (2*r)) Y).mono (show (Y.support : Set Site) ⊆
    (box (2*r-1) : Set Site)ᶜ from fun _ hi => (Finset.mem_sdiff.mp (hY.1 hi)).2)
  have hk : Measurable (fun p : Gaussian.Table (Coord Y) × Gaussian.Table (Coord Y) =>
      p.2 + p.1) := measurable_snd.add measurable_fst
  obtain ⟨q,hq,h⟩ := recover_wall hν (by omega : r < 2*r) (Gaussian.law (Coord Y))
    (continuous_vector (boxSum ν (2*r)) Y).measurable he hk hc hm hs hb
  obtain ⟨q',hq',h'⟩ := simulate hν hr hM hY hq
  refine ⟨q',hq',?_⟩
  rw [h']
  exact h



/-- One application of the noisy panel iteration for the empty bottom record. -/
def Iteration (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ d : Ramp.Rate, ∀ᶠ n : ℕ in atTop, ∃ T : Ramp.Table ν,
    Ramp.White.PanelFee ν (susceptibility ν n) T ∧ Ramp.PointBound T n d.C ∧
      Ramp.Step d T 0 n ∅

/-- A panel at fixed tolerance and radius serves all bounded interior tests. -/
def Shield (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ r : ℕ in atTop,
    ∃ Y : Ramp.Panel, Y.Fits (band r) M ∧
      (Layer.info r (2*r) ν).toReal ≤ (panelCost ν r Y).toReal + ε

theorem shield_of_strip (hν : IsFreeBoundaryState betaChi ν) (hr : Layer.StripBudget ν)
    (hi : Iteration ν) : Shield ν := by
  intro ε hε
  have hp := half_pos hε
  obtain ⟨d,hd⟩ := hi
  obtain ⟨R,hR⟩ := eventually_atTop.mp hd
  obtain ⟨C,hC,hb⟩ := Layer.bound hν hr
  obtain ⟨δ,hδ,hu,ho⟩ := choose_offset hC hp
  obtain ⟨M,hM,hm⟩ := choose_rate d δ hp
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop 0, hb, ho, hm] with r hR' hr' hb' ho' hm'
  obtain ⟨T,hf,ht,hs⟩ := hR (2*r) (by omega)
  obtain ⟨n,hn,hcap,hlim⟩ := hm'
  let g := shell r hδ hu
  have hw : Ramp.Ready d (2*r) g.width (Ramp.ratio (2*r) n) := by
    rw [shell_width]
    exact hn
  obtain ⟨Y,hY,he,_⟩ := hs.panel hν ht n g hw
  have hY' : Y.Fits (band r) M :=
    ⟨hY.1.trans (shell_support hδ hu ho'.1), (Ramp.Panel.relax hY hcap).2⟩
  have hv : g.fee T Y ≤ (panelCost ν r Y).toReal := fee_le hν hr' hf hY'.1
  have hc : r < 2*r + offset δ r := by omega
  have ha : (Layer.info r (2*r + offset δ r) ν).toReal ≤ (panelCost ν r Y).toReal + ε/2 := by
    rw [← wall_cmi hν hc]
    exact (g.raw_bound T Y).trans (add_le_add hv (he.trans hlim))
  have hn' := Layer.info_ne_top hν hc
  have hc' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hn', ENNReal.ofReal_ne_top⟩)
    (hb' _ (offset_pos δ r) ho'.1)
  rw [ENNReal.toReal_add hn' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at hc'
  exact ⟨Y,hY',by linarith only [ha,hc',ho'.2]⟩

theorem shield (hν : IsFreeBoundaryState betaChi ν) (hr : Layer.Ramp ν)
    (hi : Iteration ν) : Shield ν :=
  shield_of_strip hν (hr.strip hν) hi

theorem Shield.predict (h : Shield ν) (hν : IsFreeBoundaryState betaChi ν) :
    White.Predict ν := by
  intro d hd
  obtain ⟨M,hM,hm⟩ := h (d^4/8) (by positivity)
  refine ⟨strength M,strength_pos hM,?_⟩
  filter_upwards [eventually_gt_atTop 0, hm] with r hr h
  obtain ⟨Y,hY,hc⟩ := h
  exact fun _ hx hs hb => of_panel hν hr hM hY hc hx hs hb

end Predict

/-- The actual entropy table on the two-color unit-noise coordinates. -/
theorem predict (hν : IsFreeBoundaryState betaChi ν) (hr : Layer.Ramp ν)
    (hs : ∃ d : Ramp.Rate, ∀ᶠ r : ℕ in atTop,
      let T := Ramp.White.table hν (susceptibility ν r)
      Ramp.PointBound T r d.C ∧ Ramp.Step d T 0 r ∅) : Predict ν := by
  obtain ⟨d,hd⟩ := hs
  refine (Predict.shield hν hr ⟨d,?_⟩).predict hν
  filter_upwards [hd] with r h
  exact ⟨_, Ramp.White.panelFee hν (susceptibility ν r), h⟩

/-- The rectangular-record step with the physical table supplies both
the wall displacement bound and the empty-record panel. -/
theorem predict_of_input (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ m : ℕ, ∃ d : Ramp.Rate, ∀ᶠ r : ℕ in atTop, ∀ c : Site,
      ∀ K : Finset (Site × Site), K.card ≤ m →
        let T := Ramp.White.table hν (susceptibility ν r)
        Ramp.PointBound T r d.C ∧ Ramp.Step d T c r (K.biUnion Layer.rect)) :
    Predict ν := by
  refine predict hν (Ramp.ramp hν ?_) ?_
  · intro m
    obtain ⟨d,hd⟩ := hs m
    refine ⟨d,?_⟩
    filter_upwards [hd] with r h
    exact fun c K hk => ⟨_, h c K hk⟩
  · obtain ⟨d,hd⟩ := hs 0
    refine ⟨d,?_⟩
    filter_upwards [hd] with r h
    exact h 0 ∅ le_rfl

/-- With the true Gaussian experiment, the terminal point estimate
is automatic after increasing the rate constant. -/
theorem predict_of_step (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ m : ℕ, ∃ d : Ramp.Rate, ∀ᶠ r : ℕ in atTop, ∀ c : Site,
      ∀ K : Finset (Site × Site), K.card ≤ m →
        Ramp.Step d (Ramp.White.table hν (susceptibility ν r)) c r (K.biUnion Layer.rect)) :
    Predict ν := by
  apply predict_of_input hν
  intro m
  obtain ⟨d,hd⟩ := hs m
  refine ⟨Ramp.White.enlarge d,?_⟩
  filter_upwards [hd] with r h
  intro c K hk
  exact ⟨Ramp.White.point_bound hν r (le_max_right _ _), Ramp.White.enlarge_step (h c K hk)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White
end
