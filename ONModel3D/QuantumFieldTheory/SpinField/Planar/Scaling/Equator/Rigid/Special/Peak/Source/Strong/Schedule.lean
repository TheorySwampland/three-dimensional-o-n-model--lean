module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost data of the real path are fixed independently of its support. The sampled schedule differs only by the mass factor at the central field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open Expansion (Schedule Series Line adjusted weighted response affine)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}

def charges (S : Frame.Shell ν ceiling c) (C U D : ℝ) (hH : 0 ≤ H) :
    Schedule ν ceiling :=
  ⟨S.P,S.T,C,S.K,H,U,D,S.D,S.σ,(exp_pos _).le,S.edge,S.edge_pos,hH,S.separate.pos.le,S.holder⟩

def Modest (P : Pricing ν ceiling) (D : ℝ) (n : ℕ) :=
  ∀ (G : Frame) (he : G.ν = ν) {l : ℝ}, G.Ready (he.symm ▸ P) l →
    ∀ R ≥ (1:ℝ), ∀ f g : Point 2 → ℝ, PositiveSource f ceiling → PositiveSource g ceiling →
      (∀ x, ‖x‖ > R → g x = 0) → (∀ x, D*R^n*g x ≤ 1) →
      ∀ t : ℝ, |t| ≤ 1 →
      G.mass (affine f g t) ≤ D * G.mass f ∧ G.mass f ≤ D * G.mass (affine f g t)

theorem modest (P : Pricing ν ceiling) : ∃ D ≥ (1:ℝ), ∃ n : ℕ, Modest P D n :=
  Local.partition ν (one_le_exp (by norm_num : (0:ℝ) ≤ 10)) P

structure Release (G : Frame) (a l : ℝ) (z : Site) (f g : Point 2 → ℝ)
    (v V D K ε : ℝ) : Prop where
  series : Series K (scaledSeries G a l z f g V v)
  bound : ∀ t : ℝ, |t| ≤ 1/2 → ∀ Z : ℝ, |response G a l l z f g 0 t - Z| ≤ ε →
    |scaledSeries G a l z f g V v t| ≤ D^2*(|Z-V| + (D^2+1)*ε) ∧
    |Z-V| ≤ D^2*|scaledSeries G a l z f g V v t| + (D^2+1)*ε

theorem release {G : Frame} {a l q w : ℝ} (he : G.ν = ν)
    (hD : 1 ≤ D) (hm : Modest S.P D n)
    (path : Path f g H D n y) (hH : 0 ≤ H)
    (hs : Cloud.Slice G C a q w l) (hp : Cloud.Prepared S.P G l)
    (hρ : G.ρ = l^2) (hq : q ≤ S.σ/2)
    (hu : |G.coefficient 1 0/a| ≤ U)
    (hh : 10^8*(S.T.margin*b) ≤ 1)
    (hz : 10^7*(S.T.margin*b) ≤ ‖G.position j‖)
    (hz' : dist (G.position j) y ≤ 1) (hv : v ∈ Icc l b)
    (hw : ∀ {z : Site} {f : Point 2 → ℝ}, PositiveSource f ceiling →
      10^7*(S.T.margin*b) ≤ ‖G.position z‖ →
      G.Pairing f z (S.T.margin*b) (S.T.margin*b) S.D) :
    let A := charges S C U D hH
    Release G a l j f g v V D (A.ceiling |V| * v^(-(14:ℝ)))
      ((A.error+1)*b^(-(10:ℝ))*v^(S.σ/2)) := by
  subst ν
  intro A
  have hr : G.Ready S.P l := ⟨hp.time,hp.smooth,hp.fine,hp.room,hp.small⟩
  obtain ⟨R,hR,hs',hl⟩ := path.localize
  have hc := hm G rfl hr R hR f g path.base path.direction hs' hl
  have hb := S.T.margin_mul (hr.positive.le.trans (hv.1.trans hv.2))
  have hL : Line G (charges S C U (D*G.mass f) hH) a l q w b l l j f g 0 := by
    refine ⟨⟨S.P.free,hr.smooth,path.base.toCompactSource,path.direction.toCompactSource,
      path.positive,fun t ht => (hc t ht).1⟩,hs,hr,hq,hρ,⟨le_rfl,hv.1.trans hv.2⟩,
      ⟨le_rfl,hv.1.trans hv.2⟩,?_,?_,fun _ _ => hu,fun t ht => hw (path.positive t ht) hz,?_⟩
    · change 8 * (S.T.margin*b) ≤ 1
      linarith only [hh]
    · rw [Frame.position_zero,dist_zero_left]
      linarith only [hz,hb,hr.positive,hv.1,hv.2]
    intro t ht z hzm p hp'
    have hy' : dist p (G.position z) ≤ 1 := by linarith only [hp',hb,hh]
    have hσ : S.σ ≤ 1 := by linarith only [S.reserve,S.small.2]
    rcases Finset.mem_insert.mp hzm with rfl | h
    · exact (path.test t ht).left.holder hσ (by simp [Frame.position_zero]) hy'
    obtain rfl := Finset.mem_singleton.mp h
    exact (path.test t ht).right.holder hσ (by assumption) hy'
  have h₀ := zero_lt_one.trans_le (Frame.mass_one S.P.free hr.smooth
    path.base.toCompactSource path.base.nonneg)
  refine ⟨priced hL h₀ hv ?_,fun t ht Z hZ => accurate hL h₀ hv ht
    (K := A.error) ?_ ?_ hD (hc _ (Expansion.half_mem ht)).1
    (hc _ (Expansion.half_mem ht)).2 hZ⟩
  · apply le_of_eq
    unfold Schedule.ceiling A Schedule.high
    simp only [charges,Schedule.Q]
    ring
  · apply le_of_eq
    unfold Schedule.error A
    simp only [charges,Schedule.fee,Schedule.full,Schedule.Q]
    ring
  have hv' := hr.positive.trans_le hv.1
  have hb' := hv'.trans_le hv.2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (rpow_nonneg hb'.le _)) (rpow_nonneg hv'.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
