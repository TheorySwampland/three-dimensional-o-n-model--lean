module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.SingleWindow

/-! Insert one calibrated derivative into a marked table with
the exterior test unchanged. The small test radius can shrink
with the word length and with the actual separation margin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter MeasureTheory NonGaussian
open scoped Topology
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (prediction IsBoundedObservable)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open NonGaussian.Threshold (free_at_chi)
open CenterGap (precise)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {Y H W : ι → Probe}
    {m : ℕ} {X : ι → Fin m → Probe} {x : ι → Fin m → Site} {q r D : ℝ}

private theorem narrow {W : Probe} {n : ℕ} {b : Fin m → Site}
    (hc : Walk.Clear n r W b) (hq : q ≤ r) : Walk.Clear n q W b := by
  have hh := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) n)
  exact ⟨fun _ _ he => (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_lt (hc.far he),
    fun j => (hc.away j).mono fun _ hy => (mul_le_mul_of_nonneg_left hh (by norm_num)).trans hy⟩

theorem replace_limit (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hw : ∀ i, TestBound (W i) 1) (hx : ∀ k, Walk.Priced l N (fun i => X i k))
    (hq : 0 < q) (hu : q ≤ 1) (hc : ∀ᶠ i in l, Walk.Clear (N i) q (W i) (x i))
    (k : Fin m)
    (hy : ∀ᶠ i in l, IsBoundedObservable (Y i) ∧ DependsOn (Y i) (box ⌊q*N i⌋₊ : Set Site))
    (hh : ∀ᶠ i in l, IsBoundedObservable (H i) ∧ DependsOn (H i) (box ⌊q*N i⌋₊ : Set Site))
    (he : Tendsto (fun i => prediction (Y i - H i) ⌊q*N i⌋₊) l (𝓝 0))
    (hlim : Tendsto (fun i => value (W i) (x i) (Function.update (X i) k (H i))) l (𝓝 D)) :
    Tendsto (fun i => value (W i) (x i) (Function.update (X i) k (Y i))) l (𝓝 D) := by
  obtain ⟨M,_,hM⟩ := Walk.costs hx hq hu
  obtain ⟨C,hC,hb⟩ := exterior_bound free_at_chi ht
  have hg := (he.mul_const (M^(m-1))).const_mul (C^m)
  rw [zero_mul,mul_zero] at hg
  have hzero : Tendsto (fun i =>
      value (W i) (x i) (Function.update (X i) k (Y i)) -
      value (W i) (x i) (Function.update (X i) k (H i))) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hM,hc,hy,hh,hn.eventually (eventually_gt_atTop 0),
      ((tendsto_nat_floor_mul_atTop _ hq).comp hn).eventually_ge_atTop 2]
      with i hi hj hy' hh' hi' hq'
    obtain ⟨ha,hd⟩ := hj.move (z := x i) hq hi' (fun _ => by rw [dist_self]; positivity)
    have hv : IsBoundedObservable (W i) := ⟨(hw i).1,1,(hw i).2⟩
    rw [Real.norm_eq_abs,value_sub (fun j => (hi j).1) _ hy'.1 hh'.1 hv]
    exact value_update hb hC (hw i) hd ha (fun _ => hq') (fun j => (hi j).1)
      (fun j => (hi j).2.1) k (fun j _ => (hi j).2.2) (hy'.1.sub hh'.1)
      (fun _ _ hm => congrArg₂ (· - ·) (hy'.2 hm) (hh'.2 hm)) le_rfl
  simpa only [sub_add_cancel,zero_add] using hzero.add hlim

variable {Z : Experiment ι} {s : Marks} {t A B C : ℝ} {p d : ℕ}
    {U : Ultrafilter ι} {V : Ultrafilter (ℝ × ι)}

theorem Fits.one (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hV : (V : Filter (ℝ × ι)) ≤ CenterGap.steps (U : Filter ι))
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t)
    (k : Fin (s.length+2)) (hk : rate s k ≠ 0)
    (hh : Z.Calibrated (U : Filter ι) (fun i => Z.letters s i k)) :
    ∃ f : QFTInfra.Foundation.Point 2 → ℝ, Z.Flat s t (impulse s k) f ∧
      Tendsto (fun z => rate s k * Z.translated s t k z) (V : Filter (ℝ × ι))
        (𝓝 (work (Z.traction U s t) f)) := by
  have hX := h.priced hA hB hC s
  obtain ⟨n,D,hD,hY⟩ := hX k
  have hp := hh.priced hb h.positive h.grows hD hC hY h.stress
  obtain ⟨r,hr,hu,hg⟩ := h.clear hd hi ht.1 ht.2
  let q := min r Z.unit
  have hq : 0 < q := lt_min hr h.positive
  have hq' : q ≤ r := min_le_left ..
  have hq'' := hq'.trans hu
  obtain ⟨_,_,htrial⟩ := hh
  obtain ⟨f,hf,he⟩ := htrial q hq hq''
  obtain ⟨ha,hs⟩ := hf.toWindow.isolates h.positive
    ((half_lt_self hq).le.trans (min_le_right ..)) (h.active_center hi ht hk)
    (fun _ hj => (half_lt_self hq).trans_le (hq'.trans (h.slot_gap hr hg hj)))
  refine ⟨_,hs,?_⟩
  have hc := hg.mono (fun _ h' => narrow h' hq')
  have hm := replace_limit (x := Z.centers s t) hb h.grows hw hX hq hq'' hc k
    (precise_local h.grows hY hq hq'') (stencil_supported h.grows hY h.stress hq hq'' f) he
    (h.stencil_limit hb hw hA hB hC hd hi ht k hf.toWindow ha)
  rw [work_actuate hf.toWindow]
  exact ((CenterGap.replace hb h.grows hw hX hq hq'' hc k (hX k) hp hm).mono_left hV).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
