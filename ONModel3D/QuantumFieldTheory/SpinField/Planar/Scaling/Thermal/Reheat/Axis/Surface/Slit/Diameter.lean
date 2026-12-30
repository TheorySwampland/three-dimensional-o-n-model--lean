module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Seam.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Slit.Diameter
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.InnerMargin
import Mathlib.Tactic.Linarith

/-! Specialize to the straight slit and exhaust each side from within.
The resulting disk algebra is unchanged by removing its diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit

open Filter Set Metric Real MeasureTheory
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra
open Equator.Loop.Time
open Lower.Contact (test)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {b : ℕ → Length.Band} {U : Ultrafilter ℕ}
    {V : Filter Light.Index} [V.NeBot] {t : ℕ → ℝ}

open Lower.Slit (Curve keep window_keep)

private def straight : Curve :=
  ⟨fun _ => 0,rfl,rfl,fun _ => by norm_num,fun x y => by
    rw [sub_self,abs_zero]
    exact div_nonneg (abs_nonneg _) (by norm_num)⟩

omit [V.NeBot] in
private theorem closure_keep {r R e : ℝ} (hr : 0 < r) (hrr : r < R) (he : 0 < e) :
    closure (keep straight r e) ⊆ ball 0 R ∩ {z : ℂ | z.re ≠ 0} := by
  have hb : keep straight r e ⊆ closedBall (0 : ℂ) r :=
    inter_subset_left.trans ((Lower.Seam.disk r).subset.trans ball_subset_closedBall)
  have hx : keep straight r e ⊆ {z : ℂ | e*r ≤ |z.re|} := by
    intro z hz
    simpa only [straight,Curve.line,mul_zero,sub_zero] using hz.2
  have hc : closure (keep straight r e) ⊆ closedBall (0 : ℂ) r ∩ {z : ℂ | e*r ≤ |z.re|} :=
    closure_minimal (subset_inter hb hx)
      (isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re.abs))
  intro z hz
  exact ⟨closedBall_subset_ball hrr (hc hz).1, abs_pos.mp ((mul_pos he hr).trans_le (hc hz).2)⟩

variable {A B X Y P : Set ℂ}

theorem measured [TopologicalSpace.SeparableSpace H]
    (hprice : Price b t U) (hV : V ≤ Light.mesh U)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (hpair : Pairs b G.vacuum (planeNet G.net) t V)
    (hen : Enlargement b G.vacuum (planeNet G.net) t V)
    (ha : IsOpen A) (hA : Sweep.Window A) (hp : IsOpen P) (hn : P.Nonempty) (hs : P ⊆ A)
    (hx : IsOpen X) (hX : Sweep.Window X) (hne : X.Nonempty)
    (hd : Disjoint (closure X) (closure A))
    (hsmall : ∀ B Y : Set ℂ, IsOpen B → closure B ⊆ A → IsOpen Y → Sweep.Window Y →
      closure Y ⊆ X → ∀ ε : ℝ, 0 < ε →
      ∃ D Z : Set ℂ, IsOpen D ∧ B ⊆ D ∧ D ⊆ A ∧ Sweep.Window Z ∧ closure Z ⊆ P ∧
        ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
          ∀ᶠ p in Light.mesh U, Patch.cost b (test t ω Y) (test t ω D) p -
            Patch.cost b (test t ω Y) (test t ω Z) p ≤ ε) :
    planeNet G.net A = planeNet G.net P := by
  let I (Y B : Set ℂ) := mutualInfo G.vacuum (planeNet G.net Y) (planeNet G.net B)
  have hfi := hpair.finite hV hprice hΩ hx hX ha hA hd
  refine Lower.Seam.recover hΩ hm ha hp hn hs hx hX.bounded hne
    (hd.symm.mono subset_closure subset_closure) hfi ?_
  intro B Y hb hi hy hj
  have hY : Sweep.Window Y := ⟨hy.measurableSet,hX.bounded.subset (subset_closure.trans hj)⟩
  have hP : Sweep.Window P := ⟨hp.measurableSet,hA.bounded.subset hs⟩
  change I Y B ≤ I X P
  by_contra! hbad
  let ε := (I Y B - I X P)/4
  have hε : 0 < ε := by unfold ε; linarith only [hbad]
  obtain ⟨D,Z,hod,hbd,hda,hZ,hz,ω,hω,hcost⟩ := hsmall B Y hb hi hy hY hj ε hε
  have hD : Sweep.Window D := ⟨hod.measurableSet,hA.bounded.subset hda⟩
  have hsep := hd.mono (hj.trans subset_closure) (closure_mono hda)
  have hf := hpair.finite hV hprice hΩ hy hY hod hD hsep
  have h₀ : I Y B ≤ I Y D := hf.mutual_mono hΩ (hm.isotone hbd)
  have h₁ := (hpair ω hω hy hY hod hD hsep).lower (Patch.positive b _ _)
    (Patch.normalized b _ _) hf (sub_lt_self _ hε)
  have h₂ := hen.upper hpair hV hprice hΩ hω hY hZ hx hX hp hP hj hz
    (hd.mono_right (closure_mono hs)) (lt_add_of_pos_right _ hε)
  obtain ⟨p,h₁',h₂',hc⟩ := (h₁.and (h₂.and (hcost.filter_mono hV))).exists
  change I Y D - ε < Patch.cost b (test t ω Y) (test t ω D) p at h₁'
  change Patch.cost b (test t ω Y) (test t ω Z) p < I X P + ε at h₂'
  unfold ε at h₁' h₂' hc
  linarith only [hbad,h₀,h₁',h₂',hc]

variable [TopologicalSpace.SeparableSpace H]

theorem diameter (hprice : Price b t U) (hq : Fees b t U) (hV : V ≤ Light.mesh U)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (hpair : Pairs b G.vacuum (planeNet G.net) t V) (hen : Enlargement b G.vacuum (planeNet G.net) t V)
    (R : ℝ) (hR : 0 < R) :
    planeNet G.net (ball 0 R) = planeNet G.net (ball 0 R ∩ {z : ℂ | z.re ≠ 0}) := by
  let X := ball (0 : ℂ) (8*R) ∩ {z : ℂ | 4*R < ‖z‖}
  have hp : IsOpen (ball (0 : ℂ) R ∩ {z : ℂ | z.re ≠ 0}) :=
    isOpen_ball.inter (isClosed_eq Complex.continuous_re continuous_const).isOpen_compl
  have hP : (ball (0 : ℂ) R ∩ {z : ℂ | z.re ≠ 0}).Nonempty := by
    refine ⟨((R/2:ℝ):ℂ),?_⟩
    constructor
    · rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hR)]
      exact half_lt_self hR
    · exact (half_pos hR).ne'
  have hx : IsOpen X := isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  have hX : Sweep.Window X := ⟨hx.measurableSet,isBounded_ball.subset inter_subset_left⟩
  have hn : X.Nonempty := by
    refine ⟨((6*R:ℝ):ℂ),?_⟩
    have hpos : 0 < 6*R := mul_pos (by norm_num) hR
    have hnorm : ‖((6*R:ℝ):ℂ)‖ = 6*R := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
    constructor
    · rw [mem_ball,dist_zero_right,hnorm]
      linarith only [hR]
    · change 4*R < ‖((6*R:ℝ):ℂ)‖
      rw [hnorm]
      linarith only [hR]
  have hAway : closure X ⊆ {z : ℂ | 4*R ≤ ‖z‖} :=
    closure_minimal (fun z hz => (show 4*R < ‖z‖ from hz.2).le)
      (isClosed_le continuous_const continuous_norm)
  have hd : Disjoint (closure X) (closure (ball (0:ℂ) R)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hlo : 4*R ≤ ‖z‖ := hAway hz
    have hhi := mem_closedBall.mp (closure_ball_subset_closedBall hz')
    rw [dist_zero_right] at hhi
    linarith only [hR,hlo,hhi]
  refine measured hprice hV hΩ hm hpair hen isOpen_ball (window_ball 0 R) hp hP inter_subset_left
     hx hX hn hd ?_
  intro B Y _ hB _ hY hYX ε hε
  have hB' : closure B ⊆ ball 0 (exp (log R)) := by rwa [exp_log hR]
  obtain ⟨s,hs,hBs⟩ := Lower.Contact.disk_compact_radius hB'
  rw [exp_log hR] at hs
  let r := max s (R/2)
  have hr : 0 < r := (half_pos hR).trans_le (le_max_right _ _)
  have hrR : r < R := max_lt hs (half_lt_self hR)
  have hBr : B ⊆ ball 0 r := subset_closure.trans (hBs.trans (ball_subset_ball (le_max_left _ _)))
  have hFar : Disjoint Y (ball (0:ℂ) (4*r)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hlo : 4*R < ‖z‖ := (hYX (subset_closure hz)).2
    have hhi := mem_ball.mp hz'
    rw [dist_zero_right] at hhi
    linarith only [hrR,hlo,hhi]
  obtain ⟨e,he,_,ω,hω,hReading⟩ := sample_uniform hq straight hr hε
  exact ⟨ball 0 r,keep straight r e,isOpen_ball,hBr,ball_subset_ball hrR.le,
    window_keep straight r e,closure_keep hr hrR he,ω,hω,hReading hY hFar⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit
end
