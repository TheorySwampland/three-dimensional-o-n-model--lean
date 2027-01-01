module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Election
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover every geometric assumption from a registered label. The
registration radius may exceed the protection constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
open Real (exp)
variable {g : Graph} {z w : Atlas.Space}
  {K C H B d s η a r : ℝ} {A T : Section}
  {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
  {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
  {F : Frame κ} {χ : J →+ E} {x y : Space J} {i j : Fin g.word.1}
  {ι : Type} {I : Finset ι} {f : ι → Fin g.word.1}


variable {M P δ : ℝ} {u : Sphere} {n k : ℕ} {v : Family}
open Network.Volume (unitVolume)

open Real (log)
open Atlas.Gap (outerCost)
variable {V ε T₀ : ℝ} [NormedSpace ℝ E]

local notation "Amt" => enough F K M C H P a δ
local notation "Inv" => Cost b L D F χ w K C H M a P δ

open Projection.Registration (Model)
variable {I₀ : Type} {p : I₀ → Atlas.Space} {S : Finset I₀} {m : Model F}
def stretchBy (m : Model F) (K : ℝ) := 1 + (16*K)*(36*F.period*m.radius)

omit [Fintype κ]
theorem radius_bound (h : m.Valid p s S g) (i : Fin g.word.1) :
    m.guard*g.finalScale F.ratio.val i ≤ m.radius*s := by
  obtain ⟨j,_,hj⟩ := h.2.2.2.2 i
  exact (le_add_of_nonneg_left dist_nonneg).trans hj

theorem stretch_one (m : Model F) (hk : 0 < K) :
    1 ≤ stretchBy m K := by
  have hr := m.radius_pos
  have hp := F.period_pos
  unfold stretchBy
  exact le_add_of_nonneg_right (by positivity)

theorem registered (h : m.Valid p s S g) (hs : 0 < s) (hm : m.radius*s ≤ 1) (hk : 0 < K) :
    Domain g F m.guard (16*K) (stretchBy m K*s) := by
  refine ⟨h.2.2.2.1,?_,fun i _ => (radius_bound h i).trans hm,?_⟩
  · intro i _
    have he := h.1 i
    change F.period ^ F.octave (g.word.2 i).first = _ at he
    unfold OnGrid
    cases hh : g.word.2 i <;> rw [hh] at he <;> exact he
  intro i _
  have hv := (le_mul_of_one_le_left (Graph.final_pos (g := g) F.ratio_ge i).le
    m.guard_pos).trans (radius_bound h i)
  have hp := F.period_pos
  unfold stretchBy
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 36*F.period)) (by positivity : 0 ≤ 16*K)).trans ?_
  linarith only [hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Read at the globally chosen pole or inside a fixed cap. The
same price per occurrence works in both bounds. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
open Real (exp)
variable {g : Graph} {z w : Atlas.Space}
  {K C H B d s η a r : ℝ} {A T : Section}
  {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
  {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
  {F : Frame κ} {χ : J →+ E} {x y : Space J} {i j : Fin g.word.1}
  {ι : Type} {I : Finset ι} {f : ι → Fin g.word.1}


variable {M P δ : ℝ} {u : Sphere} {n k : ℕ} {v : Family}
open Network.Volume (unitVolume)

open Real (log)
open Atlas.Gap (outerCost)
variable {V ε T₀ : ℝ} [NormedSpace ℝ E]

local notation "Amt" => enough F K M C H P a δ
local notation "Inv" => Cost b L D F χ w K C H M a P δ

open Projection.Registration (Model)
variable {I₀ : Type} {p : I₀ → Atlas.Space} {S : Finset I₀} {m : Model F}

local notation "amt" => itemCost F K M C H P a δ ε (stretchBy m K)
local notation "profile" => (amt)^(Sigma.fst g.word) * a^count (Sigma.snd g.word) *
  exp (ε*count (Sigma.snd g.word) + δ*surface K*g.gap s)
local notation "pole" => Graph.chosen m.guard F.ratio.val g

theorem worldwide (h : m.Valid p s S g) (hs : 0 < s) (hm : m.radius*s ≤ 1)
    (hu : s ≤ 1) (hε : 0 < ε) (c : Cost b L D F χ (pole) K C H M a P δ) :
    ‖χ (g.value (pole) b L D F)‖ ≤
      farCost K P δ (Atlas.Gap.allowance*(s^3)⁻¹) * (profile) := by
  have hd : 2 ≤ m.guard := by
    have ht := (Graph.span c.fit m.spacing).1
    linarith only [ht,c.fit.protect]
  have hc := h.2.1.chosen_clear hd F.ratio_ge (fun i => (radius_bound h i).trans hm)
  have hv := (hc.safe (by linarith only [hd]) F.ratio_ge).global_gap F.ratio_ge c.norm hs hu
  rw [← mul_assoc (farCost ..),← mul_assoc (farCost ..)]
  exact upper_price ⟨c.fit,c.norm,hc,h.2.2.1,h.2.1,m.spacing⟩
    (registered h hs hm c.width_pos) c hs (stretch_one m c.width_pos) hε hv

theorem local_price (h : m.Valid p s S g) (hs : 0 < s) (hm : m.radius*s ≤ 1)
    (hc : g.Cap F.ratio.val s w) (hu : m.guard*s ≤ 1) (hε : 0 < ε) (c : Inv) :
    ‖χ (g.value w b L D F)‖ ≤
      farCost K P δ (125*(outerCost*log 4)) * (profile) := by
  obtain ⟨hc',_,hv⟩ := h.2.1.local_readable hc c.norm m.spacing
    (c.fit.one.trans (band_ge c.fit)) F.ratio_ge hs hu
  rw [← mul_assoc (farCost ..),← mul_assoc (farCost ..)]
  refine upper_price ⟨c.fit,c.norm,hc',h.2.2.1,h.2.1,m.spacing⟩
    (registered h hs hm c.width_pos) c hs (stretch_one m c.width_pos) hε ?_
  have hh : 0 ≤ g.gap s := Atlas.Gap.nonneg ..
  linarith only [hh,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
