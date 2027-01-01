module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Residual
import Mathlib.Tactic.Linarith

/-! The prefix and the inverted pattern both see uncharged area.
Their first radii exceed the height of all earlier clips. -/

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

open MeasureTheory Metric
variable {q : Sphere} {t : Atlas.Space}
local notation "R" => aperture F g i k
local notation "S" => reserveAt g d F.ratio.val i (R)

def Buffer (F : Frame κ) (g : Graph) (z : Atlas.Space) (K : ℝ)
    (u : Sphere) (T : Section) (x : Item) :=
  Padded F g z K u x ∧ Active g z K T x

omit [Fintype κ]

theorem live_center (hj : g.point i = Atlas.chart z q.1) (hr : g.initialScale i ≤ q.2.val)
    (ha : ∀ r v, v ∈ T r → r ≤ g.initialScale i / 2) {y : Item}
    (hh : q.2.val ≤ K*y.first)
    (hc : radius (y.center-q.1)+y.first ≤ K*y.first) :
    Active g z K T y := by
  refine ⟨i,hr.trans hh,?_,fun r hv => Set.disjoint_left.mpr ?_⟩
  · rw [hj]
    exact (add_le_add (Atlas.chart_short ..) le_rfl).trans hc
  intro v _ hy
  linarith only [ha _ _ hy,hr,hh,hv,g.initial_pos i]

theorem active_prefix (hp : Portal F g z t q n i d K s)
    (h : Fit F) (hu : SpanAt F q u k)
    (ha : ∀ r v, v ∈ T r → r ≤ g.initialScale i / 2) (hk : 1 ≤ K) :
    All (Buffer F g z K u T) (ring q k) := by
  intro j
  refine ⟨chain_prefix h hu hp.origin hk j,?_⟩
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    have hl := le_mul_of_one_le_left q.2.property.le hk
    refine live_center hp.point hp.first ha hl ?_
    change radius (q.1-q.1) + q.2.val ≤ _
    rw [sub_self,Mobius.Table.radius_zero,zero_add]
    exact hl

theorem active_rear (hp : Portal F g z t q n i d K s)
    (h : Fit F) (hu : SpanAt F q u k)
    (ha : ∀ r v, v ∈ T r → r ≤ g.initialScale i / 2)
    {y : Item} (hk : 9*H ≤ K) (hy : Aft F H u y) :
    Residue F g z K u T y := by
  have ht := mul_le_mul_of_nonneg_right hk y.first_pos.le
  have hd : radius (y.center-q.1) ≤ 8*u.2.val := by rw [← hu.center]; exact hy.2.2
  refine ⟨hy.trace h hu hp.origin hk,live_center hp.point hp.first ha ?_ ?_⟩
  · linarith only [ht,hy.1.1,hu.low,show 0 < u.2.val from u.2.property]
  have hl := le_mul_of_one_le_left (y.last_pos F.ratio_ge).le h.one
  linarith only [hd,ht,hy.1.1,hy.1.2,y.first_le F.ratio_ge,hl,show 0 < u.2.val from u.2.property]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Use the already registered children in the native chart of the
current chain. Its original radius is on the period grid. -/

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

open MeasureTheory Metric
variable {q : Sphere} {t : Atlas.Space}
local notation "R" => aperture F g i k
local notation "S" => reserveAt g d F.ratio.val i (R)

local notation "L₀" => induced L z w
local notation "K₀" => 16*K
local notation "η₀" => charge K δ
local notation "U₀" => Under I (fun j => Keeps g z F (K₀) (f j) T)
local notation "weight₀" => r*exp (η₀*paid T s)
local notation "body₀" => b.packet (L₀) D F.ratio q x k

theorem body (c : Cost b L D F χ w K C H M a P δ)
    (hp : Portal F g z t q n i d (K₀) s) (hu : SpanAt F q u k)
    (ha : ∀ r v, v ∈ T r → r ≤ g.initialScale i / 2)
    (hq : OnGrid F q)
    (hf : ∀ j ∈ I, Within (band F) F.ratio.val ((g.place z).2 (f j)) (.inr (q.1,q.2,n)))
    (hx : Ticket b (L₀) D F χ C a (U₀) (weight₀) x) :
    Ticket b (L₀) D F χ C a (Buffer F g z (K₀) u T)
      (C*a^k*(weight₀)) (body₀) := by
  have h₁ (y : Item) (hy : (U₀) y) :
      radius (y.center-q.1) + F.protect*y.last F.ratio.val < q.2.val/F.protect := by
    obtain ⟨j,hj,hy⟩ := hy
    have ht := hf j hj
    let v := (g.place z).2 (f j)
    change radius (v.center-q.1) + band F * v.last F.ratio.val < q.2.val / band F at ht
    have hw := ht.trans_le (div_le_div_of_nonneg_left q.2.property.le c.fit.pos (band_ge c.fit))
    have hh : radius (y.center-v.center)+F.protect*y.last F.ratio.val ≤
        band F*v.last F.ratio.val := hy.1.1
    linarith only [hw,hh,Mobius.radius_sub_le y.center v.center q.1]
  refine hx.packet c.fit c.rate hq k h₁ (active_prefix hp c.fit hu ha c.large) ?_
  intro y hy
  have ht := h₁ y hy
  obtain ⟨j,hj,hy'⟩ := hy
  have hb := hy'.2.active
  refine ⟨⟨?_,?_⟩,hb⟩
  · obtain ⟨l,hl,hl',_⟩ := hb
    exact ⟨l,hl,hl'⟩
  rw [hu.center]
  exact ht.le.trans (div_le_div₀ u.2.property.le hu.low two_pos (Book.bound c.fit))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Bound a rear reading including the original chain prefix and
all accepted descendants. The unrepeated part of the area charge is
uniform over the finite column. -/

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

open MeasureTheory Metric
variable {q : Sphere} {t : Atlas.Space}
local notation "R" => aperture F g i k
local notation "S" => reserveAt g d F.ratio.val i (R)

local notation "L₀" => induced L z w
local notation "K₀" => 16*K
local notation "η₀" => charge K δ
local notation "U₀" => Under I (fun j => Keeps g z F (K₀) (f j) T)
local notation "weight₀" => r*exp (η₀*paid T s)
local notation "body₀" => b.packet (L₀) D F.ratio q x k

set_option maxHeartbeats 1000000 in
theorem read (c : Cost b L D F χ w K C H M a P δ)
    (hp : Portal F g z t q n i d (K₀) s) (hs : Portal F g z w q n i d (K₀) s)
    (hu : SpanAt F q u k) (hi : k ≤ n)
    (hz : ‖z‖ = 1) (hm : Marking F g z i q n)
    (ha : ∀ r v, v ∈ T r → r ≤ g.initialScale i / 2)
    (hv : Valid T) (ho : T ≤ S)
    (hq : OnGrid F q)
    (hf : ∀ j ∈ I, Within (band F) F.ratio.val ((g.place z).2 (f j)) (.inr (q.1,q.2,n)))
    (hx : Ticket b (L₀) D F χ C a (U₀) (weight₀) x)
    (hy : Pays b (L₀) D F χ C a (Aft F K u) (M^2) y) :
    ‖χ ((L₀) (y*(body₀)))‖ ≤ interior F K M C P a δ r k (paid T s) (paid (S) s) := by
  have hb := body c hp hu ha hq hf hx
  have ht : Pays b (L₀) D F χ C a (Residue F g z (K₀) u T)
      (M^2 * (C*a^k*(weight₀))) (y*(body₀)) :=
    hy.mul_ticket hb c.fit c.rate (fun _ _ h₁ h₂ => h₁.padded h₂.1)
      (fun _ hr => active_rear hp c.fit hu ha (by linarith only [c.width_pos]) hr)
      (fun _ hr => ⟨hr.1.fills,hr.2⟩)
  exact ht.finish c.rate (c.interior z hz) c.pos c.exponent
    (fun _ hi' => hs.available hu hi c.fit hz hi'.1)
    (fun _ hv' => residual c.fit c.large hz hp hm hu hi hv ho hv')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
