module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Fore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Move
import Mathlib.Tactic.Linarith

/-! Evaluate the two signs separately at their natural radii. Each
uses the same cost and the same occupied part of the original graph. -/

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

local notation "L₀" => induced L z w
local notation "K₀" => 16*K
local notation "η₀" => charge K δ
local notation "U₀" => Under I (fun j => Keeps g z F (K₀) (f j) T)
local notation "weight₀" => r*exp (η₀*paid T s)
local notation "body₀" => b.packet (L₀) D F.ratio q x k

variable [NormedSpace ℝ E] {p : Sphere}
local notation "L₁" => induced L t w
local notation "P₁" => pitch F p
local notation "high₀" => Book.sphere F.ratio (P₁) k
local notation "low₀" => Book.sphere F.ratio q k
local notation "leg₀" => Keeps g t F (K₀) i (S)
local notation "a₀" => enough F K M C H P a δ

set_option maxHeartbeats 800000 in
theorem forward (c : Cost b L D F χ w K C H M a P δ)
    (hp : Portal F g z t q n i d (K₀) s)
    (hz : ‖z‖ = 1) (ht : ‖t‖ = 1) (hi : k ≤ n)
    (he : p = move z t q) (hm : Marking F g t i p n)
    (l : κ) (a' : Bool) :
    Pays b (L₁) D F χ C a (leg₀) (C*a^(n-k)*M^2)
      (tail b (L₁) D F.ratio (P₁) (n+1) k
        ((if a' then b.front J (high₀) else lift J z t ∘ b.front J (low₀)) l)) := by
  obtain ⟨m,hm',hh⟩ := c.labels t ht
  obtain ⟨h₁,h₂⟩ := hp.edge hz ht hi
  have hu : 2*K ≤ 16*K := by linarith only [c.width_pos]
  have hv : 2*F.period ≤ 16*K := by linarith only [c.enough,c.width_pos]
  subst p
  cases a' with
  | false =>
    have hy := front c.fit c.ends c.rate c.high hm' hh c.desk c.width h₁ hz ht l
    rw [move_sphere] at hy
    exact remaining c.fit c.rate hm (Bracket.before F _ k) hi hu hv hy
  | true =>
    have hy := front c.fit c.ends c.rate c.high hm' hh c.desk c.width h₂.left ht ht l
    rw [move_diagonal,diagonal] at hy
    exact remaining c.fit c.rate hm (Bracket.after F _ k) hi hu hv hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! The rear leg is either the original inverted pattern, or the
new one transported back to the native chart. -/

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

variable [NormedSpace ℝ E] {p : Sphere}
local notation "L₁" => induced L t w
local notation "P₁" => pitch F p
local notation "high₀" => Book.sphere F.ratio (P₁) k
local notation "low₀" => Book.sphere F.ratio q k
local notation "leg₀" => Keeps g t F (K₀) i (S)
local notation "a₀" => enough F K M C H P a δ

set_option maxHeartbeats 900000 in
theorem backward (c : Cost b L D F χ w K C H M a P δ)
    (hp : Portal F g z t q n i d (K₀) s) (hs : Portal F g z w q n i d (K₀) s)
    (hz : ‖z‖ = 1) (ht : ‖t‖ = 1) (hi : k ≤ n)
    (he : p = move z t q) (hm : Marking F g z i q n)
    (ha : ∀ r v, v ∈ T r → r ≤ g.initialScale i / 2) (hv : Valid T) (ho : T ≤ S)
    (hq : OnGrid F q)
    (hf : ∀ j ∈ I, Within (band F) F.ratio.val ((g.place z).2 (f j)) (.inr (q.1,q.2,n)))
    (hx : Ticket b (L₀) D F χ C a (U₀) (weight₀) x)
    (l : κ) (a' : Bool) :
    ‖χ ((L₀) (((if a' then lift J t z ∘ b.rear J (high₀) else b.rear J (low₀)) l)*(body₀)))‖ ≤
      interior F K M C P a δ r k (paid T s) (paid (S) s) := by
  obtain ⟨m,hm',hh⟩ := c.labels z hz
  obtain ⟨h₁,h₂⟩ := hp.edge hz ht hi
  subst p
  cases a' with
  | false =>
    have hy := rear c.fit c.ends c.rate c.high hm' hh c.desk c.width h₁.left hz hz l
    rw [move_diagonal,diagonal] at hy
    exact read c hp hs (SpanAt.before F q k) hi hz hm ha hv ho hq hf hx hy
  | true =>
    have hy := rear c.fit c.ends c.rate c.high hm' hh c.desk c.width h₂ ht hz l
    have hq' : q.1 ∈ Atlas.openDomain z t := h₁.domain hz (.center _)
    exact read c hp hs (SpanAt.back F k hz ht hq') hi hz hm ha hv ho hq hf hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! At a split the new physical section replaces all earlier child
sections. The resulting term carries one registered outer ticket. -/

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

variable [NormedSpace ℝ E] {p : Sphere}
local notation "L₁" => induced L t w
local notation "P₁" => pitch F p
local notation "high₀" => Book.sphere F.ratio (P₁) k
local notation "low₀" => Book.sphere F.ratio q k
local notation "leg₀" => Keeps g t F (K₀) i (S)
local notation "a₀" => enough F K M C H P a δ

omit [Fintype κ] in
theorem account (hm : Marking F g z i q n) (hi : k ≤ n) : Account g d F.ratio.val i (S) :=
  ⟨valid_seal ..,fun _ _ hv => (sealed (hm.final hi) F.ratio_ge hv).1,
    fun _ _ hv => (sealed (hm.final hi) F.ratio_ge hv).2⟩

set_option maxHeartbeats 1400000 in
theorem split (c : Cost b L D F χ w K C H M a P δ)
    (hp : Portal F g z t q n i d (K₀) s) (hs : Portal F g z w q n i d (K₀) s)
    (hz : ‖z‖ = 1) (ht : ‖t‖ = 1) (hi : k ≤ n)
    (he : p = move z t q) (hm : Marking F g z i q n) (hm' : Marking F g t i p n)
    (hq : OnGrid F q) (hr : 0 ≤ r)
    (hf : ∀ j ∈ I, Within (band F) F.ratio.val ((g.place z).2 (f j)) (.inr (q.1,q.2,n)))
    (hj : ∀ j ∈ I, g.Enclosed d F.ratio.val (f j) i)
    (hx : Bundle b (L₀) D F χ C a g z d s (K₀) (η₀) f I r x) (a' : Bool) :
    Selects χ (portal b L D F.ratio q w z t (P₁) (n+1) k a' x)
      (Record b (L₁) D F χ C a g t d s (K₀) (η₀) i ((a₀)*a^(n+1)*r)) 1 := by
  obtain ⟨T,hT,hx'⟩ := hx
  have hd : 4 ≤ d := by linarith only [hp.safe,F.period_gt]
  have ha (r) (v) (hv : v ∈ T r) : r ≤ g.initialScale i / 2 := by
    obtain ⟨j,hj',h⟩ := hT.inside _ _ hv
    exact (h.parent hd F.ratio_ge (hj _ hj')).1
  have ho := hT.reserveAt hd F.ratio_ge hj (hm.first k).1
  let f₁ := if a' then b.front J (high₀) else lift J z t ∘ b.front J (low₀)
  let f₂ := if a' then lift J t z ∘ b.rear J (high₀) else b.rear J (low₀)
  have hb := c.desk.project c.fit c.rate (f := f₁) (g := f₂) (x := (body₀))
    (tail b (L₁) D F.ratio (P₁) (n+1) k) (L₀)
    (c.interior_nonneg hr k (paid T s) (paid (S) s))
    (mul_nonneg (mul_nonneg (zero_le_one.trans c.rate.large)
      (pow_nonneg c.rate.positive.le (n-k))) (sq_nonneg M))
    (fun l => forward c hp hz ht hi he hm' l a')
    (fun l => backward c hp hs hz ht hi he hm ha hT.valid ho hq hf hx' l a')
  rw [portal_apply]
  intro O
  obtain ⟨y,hy,hy'⟩ := hb O
  exact ⟨y,⟨S,account hm hi,hy.mono (c.expense hr hi _ _) (fun _ => id)⟩,hy'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
