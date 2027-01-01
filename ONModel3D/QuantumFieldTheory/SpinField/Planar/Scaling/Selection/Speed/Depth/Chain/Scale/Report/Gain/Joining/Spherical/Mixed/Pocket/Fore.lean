module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Batch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Remain
import Mathlib.Tactic.Linarith

/-! Relate each projected sphere of a marked item to its original
physical scale. Every output before the next split uses the same
reference point. -/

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


open QFTInfra.Foundation (Point)
variable {q u : Sphere} {n k : ℕ} {R : ℝ} {u₀ : Item}

structure Marking (F : Frame κ) (g : Graph) (z : Atlas.Space) (i : Fin g.word.1)
    (q : Sphere) (n : ℕ) : Prop where
  site : (g.place z).2 i = .inr (q.1,q.2,n)
  point : g.point i = Atlas.chart z q.1
  origin : g.initialScale i = Atlas.unit q.1*q.2.val
  last : g.finalScale F.ratio.val i = Atlas.unit q.1*(q.2.val*F.ratio.val^n)

def aperture (F : Frame κ) (g : Graph) (i : Fin g.word.1) (k : ℕ) :=
  g.initialScale i * F.ratio.val^k

omit [Fintype κ]

theorem Marking.of_site (hd : 2 ≤ d) (hz : ‖z‖ = 1) (hi : Sight g d F.ratio.val z i)
    (hs : (g.place z).2 i = .inr (q.1,q.2,n)) : Marking F g z i q n := by
  have hx := hi.chart hd F.ratio_ge hz
  have hy := g.place_initial z i
  have hw := g.place_final F.ratio.val z i
  rw [hs] at hx hy hw
  exact ⟨hs,hx.symm,hy.symm,hw.symm⟩

theorem Marking.first (h : Marking F g z i q n) (k : ℕ) :
    g.initialScale i ≤ aperture F g i k ∧ aperture F g i k ≤ q.2.val*F.ratio.val^k := by
  refine ⟨le_mul_of_one_le_right (g.initial_pos _).le (one_le_pow₀ F.ratio_ge),?_⟩
  rw [aperture,h.origin]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left q.2.property.le (Atlas.unit_le _))
    (pow_nonneg F.ratio.property.le _)

theorem Marking.final (h : Marking F g z i q n) (hk : k ≤ n) :
    aperture F g i k ≤ g.finalScale F.ratio.val i := by
  rw [aperture,h.origin,h.last,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ F.ratio_ge hk) q.2.property.le) (Atlas.unit_pos _).le

theorem Marking.centered (h : Marking F g z i q n) {T : Section}
    (ha : ∀ r v, v ∈ T r → r ≤ g.initialScale i / 2)
    (hh : q.2.val ≤ K*u₀.first)
    (hc : radius (u₀.center-q.1)+u₀.first ≤ K*u₀.first) :
    Live g z K F.ratio.val i T u₀ := by
  have hl := h.origin.trans_le (mul_le_of_le_one_left q.2.property.le (Atlas.unit_le _))
  refine ⟨i,(dist_self _).trans_le (Graph.final_pos F.ratio_ge i).le,
    hl.trans hh,?_,fun r hr => Set.disjoint_left.mpr ?_⟩
  · rw [h.point]
    exact (add_le_add (Atlas.chart_short ..) le_rfl).trans hc
  intro a _ hv
  linarith only [ha r a hv,hl,hh,hr,g.initial_pos i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! The suffix and its front pattern become active strictly above
the half-aperture. Both are disjoint from the newly charged clip. -/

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


open QFTInfra.Foundation (Point)
variable {q u : Sphere} {n k : ℕ} {R : ℝ} {u₀ : Item}


variable (h : Fit F) (hm : Marking F g z i q n)
    (hk : k ≤ n) (hk₀ : F.period ≤ K)
omit [Fintype κ]

theorem Marking.fore (h : Fit F) (hm : Marking F g z i q n)
    (hk : k ≤ n) (hk₁ : 2*C ≤ K) (hk₂ : 2*F.period ≤ K)
    (hu : Bracket F q u k) (hx : Fore F C u u₀) :
    Keeps g z F K i (reserveAt g d F.ratio.val i (aperture F g i k)) u₀ := by
  constructor
  · rw [At,hm.site]
    exact hx.attach h hu hk hk₁ hk₂ ⟨i,hm.site⟩
  have ht := mul_le_mul_of_nonneg_right hk₁ u₀.first_pos.le
  have ha := (hm.first k).2.trans hu.lower
  have hh := le_mul_of_one_le_left (u₀.last_pos F.ratio_ge).le h.one
  have hd : radius (u₀.center-q.1) ≤ u.2.val := by rw [← hu.center]; exact hx.2
  refine Live.reserveAt F.ratio_ge hm.point ((g.initial_pos i).trans_le (hm.first k).1) (hm.first k).1
    ?_ ?_
  · linarith only [ht,hx.1.1,ha,show 0 < u.2.val from u.2.property]
  linarith only [ht,hx.1.1,hx.1.2,hd,hh,u₀.first_le F.ratio_ge,show 0 < u.2.val from u.2.property]

theorem Marking.suffix (h : Fit F) (hm : Marking F g z i q n)
    (hk : k ≤ n) (hk₀ : F.period ≤ K) :
    All (Keeps g z F K i (reserveAt g d F.ratio.val i (aperture F g i k)))
      (ring (Book.sphere F.ratio (pitch F q) (k+1)) (n+1-(k+1))) := by
  by_cases hh : k+1 ≤ n
  · intro j
    constructor
    · rw [At,hm.site]
      exact Terminal.suffix (v := g.place z) (q := q) h hk₀ hh ⟨i,hm.site⟩ j
    revert j
    rw [show n+1-(k+1) = (n-(k+1))+1 by omega]
    intro j
    let u := Book.sphere F.ratio (pitch F q) (k+1)
    have ht : q.2.val*F.ratio.val^k ≤ u.2.val :=
      mul_le_mul (pitch_range F q).1 (pow_le_pow_right₀ F.ratio_ge (Nat.le_succ k))
        (pow_nonneg F.ratio.property.le _) (pitch F q).2.property.le
    have hu := le_mul_of_one_le_left u.2.property.le (F.period_gt.le.trans hk₀)
    refine Live.reserveAt F.ratio_ge hm.point ((g.initial_pos i).trans_le (hm.first k).1)
      (hm.first k).1 ((hm.first k).2.trans (ht.trans hu)) ?_
    change radius (q.1-q.1)+u.2.val ≤ _
    rw [sub_self,Mobius.Table.radius_zero,zero_add]
    exact hu
  rw [show n+1-(k+1) = 0 by omega]
  exact fun j => Fin.elim0 j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Use the same candidate locations for a cut with either sign.
The two front alternatives are always read at the target chart. -/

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


open QFTInfra.Foundation (Point)
variable {q u : Sphere} {n k : ℕ} {R : ℝ} {u₀ : Item}



variable {Y : Space J}

theorem remaining (h : Fit F) (hc : Rate χ C a) (hm : Marking F g z i q n)
    (hu : Bracket F q u k) (hi : k ≤ n) (hk : 2*H ≤ K) (hk' : 2*F.period ≤ K)
    (hx : Pays b L D F χ C a (Fore F H u) r Y) :
    Pays b L D F χ C a (Keeps g z F K i (reserveAt g d F.ratio.val i (aperture F g i k)))
      (C*a^(n-k)*r) (tail b L D F.ratio (pitch F q) (n+1) k Y) := by
  rw [tail,packet_apply,← Nat.succ_sub_succ_eq_sub n k]
  refine hx.packet h hc ((pitch_grid F q).next (k+1)) _ (fun _ hy => hy.before h hu)
    (hm.suffix h hi (by linarith only [hk',F.period_pos])) ?_
  exact fun _ hy => hm.fore h hi hk hk' hu hy

omit [Fintype κ] in
theorem Marking.uncut (h : Fit F) (hm : Marking F g z i q n) (hk : F.period ≤ K)
    (ha : ∀ r v, v ∈ T r → r ≤ g.initialScale i / 2) :
    All (Keeps g z F K i T) (ring (pitch F q) (n+1)) := by
  have he := Terminal.suffix (q := q) (n := n) h hk (Nat.zero_le _)
    (v := g.place z) ⟨i,hm.site⟩
  rw [show Book.sphere F.ratio (pitch F q) 0 = pitch F q from
    Prod.ext rfl (Subtype.ext (by simp [Book.sphere])),Nat.sub_zero] at he
  intro j
  constructor
  · rw [At,hm.site]
    exact he j
  have hp := le_mul_of_one_le_left (pitch F q).2.property.le (F.period_gt.le.trans hk)
  refine hm.centered ha ((pitch_range F q).1.trans hp) ?_
  change radius (q.1-q.1)+(pitch F q).2.val ≤ _
  rw [sub_self,Mobius.Table.radius_zero,zero_add]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
