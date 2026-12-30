module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rectangle.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Enlargement
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Rate
import Mathlib.Tactic.Linarith
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Sample

/-! A measured rectangle estimate on each row gives the same lower
bound for rates when the underlying strip entropy varies.
A common placement with positive slack survives both finite
limits and the strict enlargement comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rectangle

open Set Real Filter
open Equator.Loop.Time
open Lower.Rectangle (inner measured)
open Equator.Window.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

variable {b : ℕ → Length.Band} {C d z y : ℝ}
    {l : Filter ℕ} {M : ℕ → ℝ} {Q : ℝ → ℝ → ℝ → Prop}

def Reaches (b : ℕ → Length.Band) (M : ℕ → ℝ) (l : Filter ℕ)
    (Q : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ D : ℝ, 16 ≤ D → ∀ θ ∈ Ioc (0:ℝ) (1/8), ∀ y : ℝ,
    (∀ᶠ i in l, y + 1 ≤ inner (entropy (b i)) (M i) D θ) → ∃ v : ℝ, Q D (D^2) v ∧ y < v

theorem large (a : Strips b C d)
    (hM : Tendsto M l atTop)
    (hz : Tendsto (fun i => M i * stripGap (entropy (b i)) (2*M i)) l (𝓝 z))
    (hr : Reaches b M l Q) (hy : y < z) :
    ∀ᶠ D : ℝ in atTop, ∃ v, Q D (D^2) v ∧ y * D^2 < v := by
  obtain ⟨K,hk,hx⟩ := a.bound
  obtain ⟨θ,hθ,hz'⟩ := Lower.Rectangle.margin K hy
  obtain ⟨w,hw,hw'⟩ := exists_between hz'
  let B := K + 36*C + 8*C/θ
  have hb : Tendsto (fun D : ℝ => (B+1)/D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop 16,hb.eventually_lt_const (sub_pos.mpr hw)] with D hD hd'
  have hD' : 0 < D := by linarith only [hD]
  have hB := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hD').mp hd').le hD'.le
  refine hr _ hD θ hθ _ ?_
  filter_upwards [hM.eventually_gt_atTop 0,(hM.const_mul_atTop hθ.1).eventually_ge_atTop d,
    hz.eventually_const_lt hw'] with i hi hi' hz₀
  have h := measured (strip (b i)) (a.buffer i) (a.separate i) (a.partition i)
    (hx i) hk a.nonneg hi hD hθ hi'
  unfold B at hB
  linarith only [h,hD,hB,mul_le_mul_of_nonneg_right hz₀.le (sq_nonneg D)]

theorem rate (a : Strips b C d)
    (hM : Tendsto M l atTop)
    (hz : Tendsto (fun i => M i * stripGap (entropy (b i)) (2*M i)) l (𝓝 z))
    (hr : Reaches b M l Q) :
    (z : EReal) ≤ limsup (Line.rate Q) atTop := by
  refine le_trans ?_ (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
  refine (le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr fun x hx' => ?_
  obtain ⟨y,hxy,hy⟩ := EReal.exists_between_coe_real hx'
  filter_upwards [large a hM hz hr (EReal.coe_lt_coe_iff.mp hy),
    eventually_gt_atTop 0] with D h hD
  obtain ⟨v,hv,hl⟩ := h
  have hh := (lt_div_iff₀ (sq_pos_of_pos hD)).mpr hl
  exact hxy.le.trans ((EReal.coe_le_coe_iff.mpr hh.le).trans
    (le_iSup (fun w : {a : ℝ // Q D (D^2) a} => ((w.val / D^2 : ℝ) : EReal)) ⟨v,hv⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rectangle
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rectangle

open Filter MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Geometry.Pulse (lineBox isOpen_lineBox isBounded_lineBox)
open Equator.Loop.Time
open Lower.Contact (test)
open Lower.Rectangle (inner innerUpper innerLower upper_window lower_window upper_inside
  lower_inside parallel_closure probes probes_of_lt)
open scoped Topology

variable {b : ℕ → Length.Band}

theorem sampled_lower {l : Filter ℕ}
    (t : ℕ → ℝ) {D θ y : ℝ}
    (hD : 16 ≤ D) (hθ : θ ∈ Ioc (0:ℝ) (1/8))
    (h : ∀ᶠ i in l, y + 1 ≤ inner (entropy (b i)) (exp (t i)) D θ) :
    ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
      ∀ᶠ j in Light.mesh l, y + 1/2 <
        Patch.cost b (test t ω (innerUpper D θ)) (test t ω (innerLower D θ)) j := by
  choose ω hω hsample using fun i =>
    Lower.Rectangle.pick (entropy (b i)) (strip (b i)).translate (strip (b i)).empty (exp_pos (t i)) D θ
  refine ⟨ω,hω,Light.eventually_mesh.mpr ?_⟩
  filter_upwards [h] with i hi
  let A := test t ω (innerUpper D θ)
  let B := test t ω (innerLower D θ)
  have hd : ∀ n, Disjoint (A i n) (B i n) := fun _ =>
    sites_disjoint ((upper_window D θ).magnify (exp_pos _))
      ((lower_window D θ).magnify (exp_pos _)) (Lower.Rectangle.inner_disjoint (exp_pos _) hD hθ) (ω i)
  have hlim := (partition (b i)).tendsto_info (A i 0) (B i 0)
  have hlt : y + 1/2 < cmi (entropy (b i)) (A i 0) ∅ (B i 0) := by
    change y + 1/2 < sampleInfo (entropy (b i)) _ _ (ω i)
    linarith only [hi,hsample i]
  filter_upwards [hlim.eventually_const_lt hlt, Equator.Plane.Limit.eventually_layer (A i 0),
    Equator.Plane.Limit.eventually_layer (B i 0)] with n hn ha hb
  exact (Patch.limit b i n (hd n) ha hb).eventually_const_lt hn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {l : Filter Light.Index} [l.NeBot] {s z C d : ℝ}

theorem reaches_of_enlargement (hprice : Price b t U)
    (hl : l ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hPairs : Pairs b Ω M t l) (he : Enlargement b Ω M t l) :
    Reaches b (fun i => exp (t i)) U (probes Ω M) := by
  intro D hD θ hθ y hy
  obtain ⟨ω,hω,hs⟩ := sampled_lower (b := b) t hD hθ hy
  let X := lineBox 0 (-D) (D^2) D
  let Y := lineBox 0 2 (D^2) D
  have hx : IsOpen X := isOpen_lineBox 0 (-D) (D^2) D
  have hX : UniqueCFT.Entropy.Sweep.Window X := ⟨hx.measurableSet,isBounded_lineBox 0 (-D) (D^2) D⟩
  have hy' : IsOpen Y := isOpen_lineBox 0 2 (D^2) D
  have hY : UniqueCFT.Entropy.Sweep.Window Y := ⟨hy'.measurableSet,isBounded_lineBox 0 2 (D^2) D⟩
  have hd : Disjoint (closure X) (closure Y) := parallel_closure D (D^2)
  have hf : FiniteInfo Ω (M X) (M Y) := hPairs.finite hl hprice hΩ hx hX hy' hY hd
  have hu : y+1/2 ≤ mutualInfo Ω (M X) (M Y) := by
    by_contra! hh
    have ht' := he.upper hPairs hl hprice hΩ hω (upper_window D θ) (lower_window D θ)
      hx hX hy' hY (upper_inside hD hθ) (lower_inside hD hθ) hd hh
    obtain ⟨j,hj,hj'⟩ := ((hs.filter_mono hl).and ht').exists
    exact hj.not_gt hj'
  have hv : y+1/4 < mutualInfo Ω (M X) (M Y) := by linarith only [hu]
  exact ⟨y+1/4,probes_of_lt hΩ hm hf hv,by linarith⟩

theorem lower (a : Strips b C d) (hprice : Price b t U) (ht : Tendsto t U atTop)
    (hl : l ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal (planeNet N))
    (hp : Pairs b Ω (planeNet N) t l) (he : Enlargement b Ω (planeNet N) t l)
    (hz : Limit b t U s z) :
    (z:EReal) ≤ limsup (Equator.Window.Pulse.Line.rate
      (probes Ω (planeNet (Lower.Scale.units N s)))) atTop := by
  have hs : Tendsto (fun i => t i+s) U atTop :=
    tendsto_atTop_add_const_right (U : Filter ℕ) s ht
  have hr := reaches_of_enlargement (hprice.shift s) hl hΩ
    (Lower.Scale.planar hm s) (hp.shift s) (he.shift s)
  exact rate a (tendsto_exp_atTop.comp hs) (hz (fun _ => s) tendsto_const_nhds) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rectangle
end
