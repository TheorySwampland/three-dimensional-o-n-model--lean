module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Ready

/-! Remote label mass after a prefix of a field path. The field
clock stays fixed until its first entrance. The estimates at that
time concern the graph with the field removed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram
open Arrival (place)
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response)
open Weak (ghost level)
open Weak.Lower (portion cutoff)

variable {I : Type} [Fintype I] [DecidableEq I]
    {β h f : ℝ} {s t B L M N : ℕ} {z w : Site} {D : Finset Site}

theorem Scale.field (a : Scale L B M) (hb : β ∈ Set.Ioc 0 betaChi)
    (ht : 1 ≤ t) (hh : M*t ≤ s) (hz : z ∈ box (2*s))
    (hd : ∀ x ∈ D, x-z ∈ box (3*t)) (hD : (t:ℝ)^3 ≤ D.card)
    (π : ↥(box N) → I) (S : Finset I) (hh' : 0 ≤ h)
    {q r : Option I → ℝ} (hq : 0 ≤ q) (hb' : 0 < q none)
    (hr : 0 ≤ r) (hR : r ≤ q) (he : r none = q none)
    (hf : 0 ≤ f) (hf' : f ≤ level β s * Real.sqrt (q none))
    (hclear : Linear.Clear ((q ∘ some) ∘ π) w (4*s)) :
    let G := Ring.identify (freeGraph hb.1.le (box N)) π
    let P := π ∘ place N w
    (∀ u ∈ box (3*s), ∀ v ∈ box (3*s),
      response G (r ∘ some) (P u) (P v) ≤ 2 * spinTwoPoint (XY.freeState β) (v-u)) →
    (∀ u ∈ box (3*s), response (ghost G S hh') q (some (P u)) none ≤ f) →
    Weak.Loss.damage (ghost G S hh') q (box (3*s)) (some ∘ P) r ≤
      cutoff (portion B) β s t * ((box (3*s)).card:ℝ)^2 →
      Weak.Loss.damage G (q ∘ some) D P (r ∘ some) / (D.card:ℝ)^2 ≤ 2 * level β s ^ 2 ∧
        Ready G (r ∘ some) P β B s t D := by
  intro G P hu hcap hl
  obtain ⟨hB,hs⟩ := a.radius ht hh
  obtain ⟨h₁,h₂⟩ := Weak.Lower.bounds π S hh' hb a.six a.paid hB ht hs hD
    (fun x hx => a.interior hh hz (hd x hx)) hq hb' hr hR he hf hf' hclear hcap hl
  exact ⟨h₁,hD,a.inside hh hz hd,h₂,hu⟩

theorem Scale.ordinary (a : Scale L B M) (hb : β ∈ Set.Ioc 0 betaChi)
    (ht : 1 ≤ t) (hh : M*t ≤ s) (hz : z ∈ box (2*s))
    (hd : ∀ x ∈ D, x-z ∈ box (3*t)) (hD : (t:ℝ)^3 ≤ D.card)
    (S : Finset ↥(box N)) (hh' : 0 ≤ h)
    {q r : Option ↥(box N) → ℝ} (hq : 0 ≤ q) (hb' : 0 < q none)
    (hr : 0 ≤ r) (hR : r ≤ q) (he : r none = q none)
    (hf : 0 ≤ f) (hf' : f ≤ level β s * Real.sqrt (q none))
    (hclear : Linear.Clear (q ∘ some) w (4*s)) :
    let G := freeGraph hb.1.le (box N)
    let P := place N w
    (∀ u ∈ box (3*s), response (ghost G S hh') q (some (P u)) none ≤ f) →
    Weak.Loss.damage (ghost G S hh') q (box (3*s)) (some ∘ P) r ≤
      cutoff (portion B) β s t * ((box (3*s)).card:ℝ)^2 →
      Weak.Loss.damage G (q ∘ some) D P (r ∘ some) / (D.card:ℝ)^2 ≤ 2 * level β s ^ 2 ∧
        Ready G (r ∘ some) P β B s t D :=
  a.field hb ht hh hz hd hD id S hh' hq hb' hr hR he hf hf' hclear
    (clear hb hclear (show 3*s ≤ 4*s by omega) (fun j => hR (some j)))

open Ring.Patch (oneRoot)

theorem Cover.field {H i : ℕ} (hc : Cover H) (hH : 1 ≤ H) (a : Scale L B M)
    (hb : β ∈ Set.Icc (betaChi/2) betaChi) (hi : Weak.Peak β i)
    (ht : 1 ≤ t) (hh : M*t ≤ 2^i) (hz : z ∈ box (2*2^i))
    (hd : ∀ x ∈ D, x-z ∈ box (3*t)) (hD : (t:ℝ)^3 ≤ D.card)
    {R : Finset ↥(box N)}
    (hs : ∀ u ∈ box (3*2^i), ∀ x ∈ R, (↑(H*2^i:ℕ):ℝ) ≤ 4 * ‖x.val - (w+u)‖)
    (S : Finset (Option ↥(box N))) (hh' : 0 ≤ h)
    {q r : Option (Option ↥(box N)) → ℝ} (hq : 0 ≤ q) (hb' : 0 < q none)
    (hu : q ∘ some ≤ 1) (hr : 0 ≤ r) (hR : r ≤ q) (he : r none = q none)
    (hf : 0 ≤ f) (hf' : f ≤ level β (2^i) * Real.sqrt (q none))
    (hclear : Linear.Clear ((q ∘ some) ∘ oneRoot R) w (4*2^i)) :
    let G := Ring.identify (freeGraph (in_band hb).1.le (box N)) (oneRoot R)
    let P := oneRoot R ∘ place N w
    (∀ u ∈ box (3*2^i), response (ghost G S hh') q (some (P u)) none ≤ f) →
    Weak.Loss.damage (ghost G S hh') q (box (3*2^i)) (some ∘ P) r ≤
      cutoff (portion B) β (2^i) t * ((box (3*2^i)).card:ℝ)^2 →
      Weak.Loss.damage G (q ∘ some) D P (r ∘ some) / (D.card:ℝ)^2 ≤ 2 * level β (2^i) ^ 2 ∧
        Ready G (r ∘ some) P β B (2^i) t D := by
  have hp (u : Site) (hu : u ∈ box (3*2^i)) : w+u ∈ box N :=
    hclear.room _ (Critical.Cut.box_subset (by omega) hu)
  exact a.field (in_band hb) ht hh hz hd hD (oneRoot R) S hh' hq hb' hr hR he hf hf' hclear
    (hc.identified hH hb hi hp hs (fun j => (hR (some j)).trans (hu j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
