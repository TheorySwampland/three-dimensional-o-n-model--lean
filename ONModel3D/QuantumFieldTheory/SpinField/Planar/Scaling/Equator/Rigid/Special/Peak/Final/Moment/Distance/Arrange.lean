module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Setting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Combined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Late
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the sparse guard before the time threshold and before requesting a rate of screening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


variable {ν : Construction.Mesh.Grid.Law} {e m ξ α U η T j K₀ C₀ C₁ K₁ : ℝ}
open Filter


theorem arrange (Y : Shell ν B g) (hB : 1 ≤ B) (hν : IsFreeBoundaryState betaChi ν)
    (hj : 8*Y.η ≤ j) (hη : 8*Y.η ≤ 1/4)
    (hK : 1 ≤ K₀) (hC : 1 ≤ C₀) (hk : Kernel.Remote.Target ν B j K₀ C₀) :
    ∃ b U T K L, 0 < b ∧ 1 ≤ U ∧ 0 ≤ L ∧ ∀ e ∈ Ioc (0:ℝ) (min b Y.η),
      ∀ p ∈ Ioc (0:ℝ) e, ∀ D : ℝ,
        Each Y e p D (fun F h W M a q l _ =>
          Driver F (h ▸ Y) W M a q p D l b U Y.η T K L j K₀ C₀) := by
  obtain ⟨b₀,hb⟩ := opening Y
  have hr : 0 < 10^7*(8*Y.W)*Y.T.margin :=
    mul_pos (mul_pos (by norm_num) (by linarith only [Y.wide.2]))
      (by linarith only [Y.T.margin_ge])
  let b := min b₀ (1/(10^7*(8*Y.W)*Y.T.margin))
  have h₀ : b ≤ b₀ := min_le_left ..
  have hp : 0 < b := lt_min hb.unit.1 (by positivity)
  have ho : Opening Y b :=
    ⟨⟨hp,h₀.trans hb.unit.2⟩,by linarith only [hb.small,h₀],
      (mul_le_mul_of_nonneg_left h₀ (by linarith only [Y.T.margin_ge])).trans hb.inner⟩

  have hw : 10^7*(8*Y.W)*(Y.T.margin*b) ≤ 1 := by
    rw [← mul_assoc,mul_comm _ b,← le_div_iff₀ hr]
    exact min_le_right ..
  obtain ⟨U,hU,hu⟩ := Source.Tail.Band.allow hν hB
  obtain ⟨L,hL,hl⟩ := Sparse.growth Y
  obtain ⟨T,hT,ht⟩ := ((eventually_ge_atTop (10^10:ℝ)).and
    ((tendsto_rpow_atTop Y.small.1).eventually_ge_atTop (g.cost*10^33))).exists
  obtain ⟨K,hK',hk₁,hk₂,hk₃⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop Y.P.A).and ((eventually_ge_atTop (Sparse.base Y b T)).and
      (eventually_ge_atTop (totalCost Y b U Y.η))))).exists
  have hy : Sparse.Plan Y b U Y.η T K := ⟨hK',hT,ht,hk₁,hk₂,hk₃,hw⟩
  obtain ⟨N,hn⟩ := Fee.late Y hp hu hB ho hU
    ⟨Y.small.1,Y.small.2.trans (by norm_num)⟩ K₀
  refine ⟨b,U,T,K,L,hp,hU,hL.le,fun e he p hh D => ⟨N,?_⟩⟩
  intro F hF W M a q l m hM _ hw hs
  subst ν
  obtain ⟨h₁,h₂⟩ := hn F rfl hM hw (hs.tiny.trans (he.2.trans (min_le_left ..)))
    (hh.2.trans (he.2.trans (min_le_right ..)))
  exact ⟨h₁,hy,hl,hL.le,hk,h₂,le_rfl,hC,hK,hj,hη⟩

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
