module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Trade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Lift
import Mathlib.Tactic.Abel

/-! An observable output has zero conditional covariance. Expand the
log likelihood and this output in the interior, and exchange the two
entries. Only the translation differences and a small error survive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference NonGaussian
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical.Cut (box_subset)
open scoped Classical

variable {X A : Type} [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {P : Precision} {s k N n m i j : ℕ} {p : Marginals X} {b : X → A}
    {v z : Site} {f g : Word X s → ℝ}

variable {F G : Word X N → ℝ}

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype X] in
theorem Outside.exterior (h : Outside n F) (b : X → A) : Exterior b n F :=
  fun x y _ he => h x y fun i hi => he i fun hv =>
    hi (box_subset (Nat.sub_le n 4) hv)

theorem Pairing.boundary (h : Pairing P p b hq k s N)
    (hf : ∀ x, |f x| ≤ P.H^16)
    (hg : Bulk P (p N) k (8*s) (3*s) 16 64 G g) :
    Moment (p N) k (P.err 82) (fun x =>
      cov (p N) (terminal b) (placed f N 0) G x -
      cov (p N) (terminal b) (placed f N 0) (bulk (8*s) g) x) := by
  obtain ⟨H,hH,hB,hE⟩ := hg.split
  obtain ⟨ε,hsh,he⟩ := h.far
  have hf₀ := placed_bound (P.pow_pos _).le hf N 0
  have h₀ := hsh.cov h.pos (P.err_nonneg 1) he (P.pow_pos 16) hf₀
    (placed_reads (Critical.mem_box_norm.mpr (by simp) : (0:Site) ∈ box 0)
      (by omega) f) (P.pow_pos 16) hB (hH.exterior b)
  have hp : P.H^16*(2*P.H^16)*P.err 1 ≤ P.err 34 := by
    rw [mul_left_comm,← pow_add,mul_assoc,P.err_mul]
    exact P.err_increase (by norm_num) _
  have h₁ := hE.against (terminal b) h.pos hf₀
  rw [cov_comm,cov_sub,cov_sub] at h₁
  simpa only [sub_add_cancel] using! h₁.join (h₀.mono hp) h.pos

theorem Pairing.cancel (h : Pairing P p b hq k s N) (hh : Homogeneous q)
    (hf : Bulk P (p N) k (8*s) (3*s) 16 64 F f)
    (hg : Bulk P (p N) k (8*s) (3*s) 16 64 G g)
    (hF : Sees (terminal b) F) {d : ℝ} (hd : 0 < d)
    {W : Word A N → ℝ} (hw : Moment (p N) k (P.err 80) (fun x =>
      W (terminal b x) - cov (p N) (terminal b) (placed f N 0) G x)) :
    ApproxShifts hh hq k d (pathCost d N (P.H^33)) (P.err 85)
      ((Hilbert.tests q).expand (box N) W) := by
  have h₁ := hw.chain (h.boundary hf.cell hg) h.pos
  have h₂ := h.boundary hg.cell hf
  rw [cov_known _ hF] at h₂
  have hx : NormLE q k (P.err 83)
      ((Hilbert.tests q).expand (box N) W - jointRow p b hq N f g) := by
    rw [jointRow,predictor,(Hilbert.tests q).expand_sub]
    refine Moment.expand (hp := hq) ?_ h.pos
    rw [← (h.send N).moment]
    simp only [Pi.sub_apply,← (h.send N).expect,expect_cov]
    exact h₁
  have hy : NormLE q k (P.err 82) (jointRow p b hq N g f) := by
    refine (h.send N).prediction h.pos ?_
    simpa only [Pi.zero_apply,sub_zero] using h₂.reverse
  have he : NormLE q k (P.err 84) (_ - _ + _) := (hx.add hy h.pos).mono (P.err_plus 83 82)
  have he' : NormLE q k (P.err 84)
      ((Hilbert.tests q).expand (box N) W - (jointRow p b hq N f g - jointRow p b hq N g f)) := by
    convert he using 1
    abel
  exact ((h.trade hh hg.cell hf.cell hd).perturb he' h.pos).mono
    le_rfl le_rfl (P.err_plus 84 36)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
