module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Oscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Compare arbitrary cutoff radii that agree in a common interior disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

open Source.Expansion (raw)
variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

open Equator.Quiet.Profile.Insertion (Edge cut_mem cut_zero cut_one)
variable {δ ρ τ σ D₀ : ℝ} {w' : Window}

open Source.Lattice (scalePrice Units chartDecay sourcePrice fieldCost chartDecay_pos sourcePrice_pos)

theorem field_tail (hu : Units 0 σ 0 0 K) (hb : scalePrice F.ν H)
    (hh : sourcePrice H K ≤ L) (ht : F.t = G.t) (hv : G.ν = F.ν)
    (hw : 1 ≤ w.f) (hw' : 1 ≤ w'.f) (hd : 0 < D₀)
    (h₁ : D₀ ≤ w.f) (h₂ : D₀ ≤ w'.f) (x : Point 2) :
    |Single.field G w' 0 σ 0 x - Single.field F w 0 σ 0 x| ≤ L*D₀^(-(17/4:ℝ)) := by
  have hs := sourcePrice_pos hb.1 hu.one
  have hl := hs.trans_le hh
  have hF : Single.field G w' 0 σ 0 x = Single.field F w' 0 σ 0 x := by
    simp only [Single.field,Frame.source,hv,ht]
  rw [hF,field_eq,field_eq]
  rcases le_or_gt ‖x‖ D₀ with hx|hx
  · rw [Frame.source,Frame.source,cut_one (zero_lt_one.trans_le hw') (hx.trans h₂),
      cut_one (zero_lt_one.trans_le hw) (hx.trans h₁),sub_self,abs_zero]
    positivity
  have hi : sourcePrice H K*chartDecay x ≤ L*D₀^(-(17/4:ℝ)) := by
    exact mul_le_mul hh (rpow_le_rpow_of_nonpos hd
      (hx.le.trans (le_add_of_nonneg_left zero_le_one)) (by norm_num)) (chartDecay_pos _).le hl.le
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · exact (sub_le_self _ (hu.field hb w.f x).1).trans ((hu.field_le hb w'.f x).trans hi)
  exact (sub_le_self _ (hu.field hb w'.f x).1).trans ((hu.field_le hb w.f x).trans hi)

theorem Cells.source (h : Cells F G B ρ) (hu : Units 0 σ 0 0 K)
    (hb : scalePrice F.ν H) (hc : ∀ t, |codim F.ν t| ≤ C)
    (he : Edge J) (hj : 0 < J) (hw : 1 ≤ w.f) (hw' : 1 ≤ w'.f)
    (hd : 0 < D₀) (h₁ : D₀ ≤ w.f) (h₂ : D₀ ≤ w'.f)
    (hr : 4*w.f ≤ R) (hr' : 4*w'.f ≤ R)
    (hh : Far.coefficient H C J*K^20 ≤ L) (hρ : 2*ρ ≤ 1) :
    Load (Single.field F w 0 σ 0) (Single.field G w' 0 σ 0) H R (2*ρ)
      (L*D₀^(-(17/4:ℝ))+L*(2*ρ)) := by
  obtain ⟨hp,hf⟩ := joint_price hu hb ((abs_nonneg _).trans (hc 0)) hj
  have hi := (le_add_of_nonneg_right hf).trans (hp.trans hh)
  refine ⟨positive h.law hb hu.positive hw,
    positive (by rw [h.equal]; exact h.law) (by rw [h.equal]; exact hb) hu.positive hw',
    field_extinct hw hr,field_extinct hw' hr',fun x y hxy => ?_⟩
  exact (abs_sub_le _ _ _).trans (add_le_add
    (field_tail hu hb hi h.clock h.equal hw hw' hd h₁ h₂ x)
    (oscillation hu hb h.law hc he hj hw hh hρ hxy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
