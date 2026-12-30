module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Arrival
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Order
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Tilted means with moving source and moving sensor. Both are squeezed
between fixed positive tests, and the response inequality turns a small
uniform error of the tests into a small error of the reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open Stress.Fixed.Construction.Response (mesh)
open Sphere
open Sphere.Probe (transverse mean zero_window lattice_response sum_window)
open Sphere.Barrier.Taylor (mean_linear)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b f g w : RealTest} {t e : ℝ}

theorem scale_window (he : 0 ≤ e) (hw : Collision.Window w) : Collision.Window (e • w) :=
  ⟨hw.1.smul_left,fun x => mul_nonneg he (hw.2 x)⟩

theorem sub_window (ha : Collision.Window a) (hb : Collision.Window b) (h : ∀ x, a x ≤ b x) : Collision.Window (b-a) :=
  ⟨hb.1.sub ha.1,fun x => sub_nonneg.mpr (h x)⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
include hν hS

theorem pair_nonneg (t : ℝ) (hf : Collision.Window f) (hg : Collision.Window g) : 0 ≤ transverse (actual ν S t) 0 f g := by
  refine ge_of_tendsto (Probe.Box.pair_limit hν hS (fieldUnit ν t) (mesh (width t))
    zero_window hf hg) (.of_forall fun Ω => ?_)
  rw [Probe.Box.pair_eq]
  have h₁ := Probe.Box.weights_nonneg (fieldUnit ν t) (mesh (width t)) Ω hf
  have h₂ := Probe.Box.weights_nonneg (fieldUnit ν t) (mesh (width t)) Ω hg
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (h₁ i) (h₂ j)) (Current.Twist.transverse_nonneg _ _ _)

theorem source_mono (t : ℝ) (ha : Collision.Window a) (hb : Collision.Window b) (hf : Collision.Window f) (h : ∀ x, a x ≤ b x) :
    mean (actual ν S t) a f ≤ mean (actual ν S t) b f := by
  have hr := (lattice_response hν hS (fieldUnit ν t) (mesh (width t)) ha (sub_window ha hb h) hf).1
  rw [add_sub_cancel] at hr
  exact sub_nonneg.mp hr

theorem sensor_mono (t : ℝ) (ha : Collision.Window a) (hf : Collision.Window f) (hg : Collision.Window g) (h : ∀ x, f x ≤ g x) :
    mean (actual ν S t) a f ≤ mean (actual ν S t) a g := by
  have hl := mean_linear (actual_regular hν hS t) ha
  have hn := mean_nonneg hν hS t ha (sub_window hf hg h)
  rw [hl.map_sub] at hn
  exact sub_nonneg.mp hn

/-- The response to a small uniform enlargement of the source and of the sensor. -/
theorem enlarge_le (t : ℝ) (he : e ∈ Icc (0:ℝ) 1) {a' f' : RealTest} (ha : Collision.Window a) (ha' : Collision.Window a')
    (hf : Collision.Window f) (hf' : Collision.Window f') (hw : Collision.Window w) (h₁ : ∀ x, a' x ≤ a x + e*w x)
    (h₂ : ∀ x, f' x ≤ f x + e*w x) : mean (actual ν S t) a' f' ≤ mean (actual ν S t) a f +
      e*(transverse (actual ν S t) 0 f w + mean (actual ν S t) (a+w) w) := by
  have hew := scale_window he.1 hw
  have hae := sum_window ha hew
  have hfe := sum_window hf hew
  have hl := mean_linear (actual_regular hν hS t) hae
  have hr := lattice_response hν hS (fieldUnit ν t) (mesh (width t)) ha hew hf
  have hs : mean (actual ν S t) (a+e • w) f ≤ mean (actual ν S t) a f +
      e*transverse (actual ν S t) 0 f w := by
    rw [← Probe.transverse_smul]
    exact sub_le_iff_le_add'.mp (hr.2.1.trans hr.2.2)
  have hm : mean (actual ν S t) (a+e • w) w ≤ mean (actual ν S t) (a+w) w :=
    source_mono hν hS t hae (sum_window ha hw) hw fun x =>
      add_le_add le_rfl (mul_le_of_le_one_left (hw.2 x) he.2)
  calc
    _ ≤ mean (actual ν S t) (a+e • w) f' := source_mono hν hS t ha' hae hf' h₁
    _ ≤ mean (actual ν S t) (a+e • w) (f+e • w) := sensor_mono hν hS t hae hf' hfe h₂
    _ = mean (actual ν S t) (a+e • w) f + e*mean (actual ν S t) (a+e • w) w := by
      rw [hl.map_add,hl.map_smul,smul_eq_mul]
    _ ≤ (mean (actual ν S t) a f + e*transverse (actual ν S t) 0 f w) +
        e*mean (actual ν S t) (a+w) w := add_le_add hs (mul_le_mul_of_nonneg_left hm he.1)
    _ = _ := by ring

theorem moving_mean {Q : FieldLaw 2} {t : ℕ → ℝ} {q : RealTest} {A F : ℕ → RealTest} {η : ℕ → ℝ}
    (hl : HasFieldLimit atTop (fun i => actual ν S (t i)) Q) (hq : Collision.Window q) (hf : Collision.Window f)
    (hw : Collision.Window w) (hA : ∀ᶠ i in atTop, Collision.Window (A i)) (hF : ∀ᶠ i in atTop, Collision.Window (F i))
    (hη : ∀ i, 0 ≤ η i) (h₀ : Tendsto η atTop (𝓝 0))
    (h₁ : ∀ᶠ i in atTop, ∀ x, |A i x - q x| ≤ η i*w x)
    (h₂ : ∀ᶠ i in atTop, ∀ x, |F i x - f x| ≤ η i*w x) :
    Tendsto (fun i => mean (actual ν S (t i)) (A i) (F i)) atTop (𝓝 (mean Q q f)) := by
  have hr (i : ℕ) := actual_regular hν hS (t i)
  let K (i : ℕ) := transverse (actual ν S (t i)) 0 (f+w) w + mean (actual ν S (t i)) (q+w+w) w
  have hK := (Probe.transverse_mesh hl hr zero_window (sum_window hf hw) hw).add
    (Probe.mean_mesh hl hr (sum_window (sum_window hq hw) hw) hw)
  have hm := Probe.mean_mesh hl hr hq hf
  have hd : Tendsto (fun i => mean (actual ν S (t i)) (A i) (F i) - mean (actual ν S (t i)) q f)
      atTop (𝓝 0) := by
    have hs := h₀.mul hK
    rw [zero_mul] at hs
    refine squeeze_zero_norm' ?_ hs
    filter_upwards [hA,hF,h₁,h₂,h₀.eventually (ge_mem_nhds one_pos)] with i ha hf' h₁ h₂ h₃
    have he : η i ∈ Icc (0:ℝ) 1 := ⟨hη i,h₃⟩
    have hle (x : QFTInfra.Foundation.Point 2) : η i*w x ≤ w x := mul_le_of_le_one_left (hw.2 x) h₃
    have tadd (g : RealTest) (hg : Collision.Window g) (hg' : ∀ x, g x ≤ (f+w) x) :
        transverse (actual ν S (t i)) 0 g w ≤ transverse (actual ν S (t i)) 0 (f+w) w := by
      have hn := pair_nonneg hν hS (t i) hw (sub_window hg (sum_window hf hw) hg')
      have ha := Probe.transverse_add (hr i) zero_window w g (f+w-g)
      rw [add_sub_cancel] at ha
      rw [Probe.transverse_comm _ _ g,Probe.transverse_comm _ _ (f+w),ha]
      exact le_add_of_nonneg_right hn
    have hup := enlarge_le hν hS (t i) he hq ha hf hf' hw
      (fun x => by linarith only [(abs_le.mp (h₁ x)).2]) (fun x => by linarith only [(abs_le.mp (h₂ x)).2])
    have hlow := enlarge_le hν hS (t i) he ha hq hf' hf hw
      (fun x => by linarith only [(abs_le.mp (h₁ x)).1]) (fun x => by linarith only [(abs_le.mp (h₂ x)).1])
    have e₁ := tadd f hf fun x => le_add_of_nonneg_right (hw.2 x)
    have e₂ := tadd (F i) hf' fun x => by
      change F i x ≤ f x+w x
      linarith only [(abs_le.mp (h₂ x)).2,hle x]
    have e₃ := source_mono hν hS (t i) (sum_window hq hw) (sum_window (sum_window hq hw) hw) hw
      fun x => le_add_of_nonneg_right (hw.2 x)
    have e₄ := source_mono hν hS (t i) (sum_window ha hw) (sum_window (sum_window hq hw) hw) hw
      fun x => by
        change A i x+w x ≤ q x+w x+w x
        linarith only [(abs_le.mp (h₁ x)).2,hle x]
    have hkup := mul_le_mul_of_nonneg_left (add_le_add e₁ e₃) (hη i)
    have hklow := mul_le_mul_of_nonneg_left (add_le_add e₂ e₄) (hη i)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hlow,hklow],by linarith only [hup,hkup]⟩
  have h := hd.add hm
  rw [zero_add] at h
  exact h.congr fun i => sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
