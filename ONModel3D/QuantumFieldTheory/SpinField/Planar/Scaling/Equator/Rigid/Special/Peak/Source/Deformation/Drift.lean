module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Deformation.Probe
import Mathlib.Tactic.Ring

/-! A fixed shift of the logarithmic aperture is absorbed by
the change of local optical length. This uses the limiting
increments of the calibrated profile, before any derivative
of the lattice insertion is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Stress.Fixed Critical
open Decay (Mask probe)
open scoped Topology

def Drift (φ : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, Tendsto (fun r => φ (r+c) - φ r) atTop (𝓝 (c * Reference.shiftValue φ 1))

variable {φ : ℝ → ℝ}

def reading (φ : ℝ → ℝ) (v t c : ℝ) (A : ℝ → Mask) (q : ℝ × ℝ) : Decay.Reading :=
  ⟨A (exp (-(q.1+c))),A (exp (-(q.2+c))),coefficientValue φ q.1 v (t+c)⟩

theorem correction (h : Drift φ) (v t c : ℝ) :
    Tendsto (fun r => coefficientValue φ r v (t+c) - coefficientValue φ (r+c) v t)
      atTop (𝓝 0) := by
  have ht := ((h c).const_sub (c * Reference.shiftValue φ 1)).mul_const v
  rw [sub_self,zero_mul] at ht
  exact ht.congr fun r => by unfold coefficientValue; ring

theorem radius (c : ℝ) :
    Tendsto (fun r => exp (-(r+c))) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_atTop_add_const_right atTop c tendsto_id),.of_forall fun _ => exp_pos _⟩

theorem Changes.small {A : ℝ → Mask} (h : Changes A) (φ : ℝ → ℝ) (v t c : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ q in shrinking, ∃ r < ε, Decay.Fits r (reading φ v t c A q) := by
  obtain ⟨_,_,hc⟩ := h
  have hh := (radius c).eventually hc
  rw [shrinking,eventually_curry_iff]
  filter_upwards [hh, (radius c).eventually (Ioo_mem_nhdsGT hε)] with r hr hr'
  filter_upwards [hh,eventually_ge_atTop r] with s hs hs'
  exact ⟨_,hr'.2,hr.1,_,exp_le_exp.mpr (neg_le_neg (add_le_add hs' le_rfl)),hs.1⟩

theorem leg_difference (F : Frame) (a : ℝ) (p : Site) (g : Point 2 → ℝ) (φ : ℝ → ℝ)
    (v t c r s : ℝ) (A : ℝ → Mask) :
    let X := Reference.scalar F a
    let u := exp (-(r+c))
    let w := exp (-(s+c))
    let k := coefficientValue φ r v (t+c)
    let k' := coefficientValue φ (r+c) v t
    model F a p g φ v t (r+c,s+c) - Decay.corrected F X g p (reading φ v t c A (r,s)) =
      -(probe F X none p (A u) g - shield F X none p u g) +
        k • (probe F X (some 0) p (A w) g - shield F X (some 0) p w g) +
        (k-k') • shield F X (some 0) p w g := by
  simp only [model,Cloud.corrected,Decay.corrected,reading,smul_sub,sub_smul]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation
end
