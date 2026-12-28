module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Local.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Erase

/-! The same diagonal window on the field graph with zero radius
at the field vertex. Only the ordinary spread estimate is needed
on the physical graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge (response response_mono freeGraph)
open Current.Twist.Row.Jump (tile erase_response full)
open Current.Twist.Row.Label (erase_four)
open Current.Twist.Row.Label.Diagonal (Local Spread)
open Weak (ghost level erase target)
open Weak.Choose (At)
open Arrival (place)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {P : Site → I} {S : Finset I}
    {q r : Option I → ℝ} {D T : Finset Site} {d K b g h : ℝ} {hh : 0 ≤ h}

theorem lift_spread {i : Site} {V : Finset Site} (hr : r none = 0)
    (a : Spread G (r ∘ some) D P T K g b i V) :
    Spread (ghost G S hh) r D (some ∘ P) T K g b i V := by
  refine ⟨a.inside,a.cover,?_,?_,?_⟩
  · simpa only [Function.comp_apply,erase_response G S hh hr] using a.leg
  · simpa only [Function.comp_apply,erase_four G S hh hr] using a.upper
  · simpa only [Function.comp_apply,erase_four G S hh hr] using a.mass

theorem lift_local (hr : r none = 0) (a : Local G (r ∘ some) D P T K g b) :
    Local (ghost G S hh) r D (some ∘ P) T K g b := by
  refine ⟨a.one,a.positive,a.double,a.nonempty,a.inside,a.size,?_,?_,?_,?_,?_⟩
  · exact fun _ hi _ hj e => a.injective hi hj (Option.some.inj e)
  · exact a.full
  · simpa only [Function.comp_apply,erase_response G S hh hr] using a.lower
  · simpa only [Function.comp_apply,erase_response G S hh hr] using a.row
  · intro i hi
    obtain ⟨V,hV⟩ := a.spread i hi
    exact ⟨V,lift_spread hr hV⟩

variable {β : Band} {N s t L : ℕ} {w z : Site} {π : ↥(box N) → I} {p : I → Site}

theorem Wide.ghost (a : Wide β d L t) (hd : 0 < d) (hb : 0 < b)
    (ht : 1 ≤ t) (hD : (t:ℝ)^3 ≤ D.card) (hs : D ⊆ tile t z)
    (hK : 2744 ≤ K) (hk : 288 * Critical.slidingConstant ≤ K*d)
    (hr : r none = 0) (h₁ : r ∘ some ≤ q ∘ some)
    (h₂ : Linear.Clear ((r ∘ some) ∘ π) (w+z) (L*t))
    (h₃ : Linear.Clear ((q ∘ some) ∘ π) w (4*s)) (h₄ : tile (2*t) z ⊆ box (3*s)) :
    let G := Ring.identify (freeGraph (in_band β.property).1.le (box N)) π
    let P := π ∘ place N w
    let T := tile (2*t) z
    Frame G π S p w (4*s) → full G (q ∘ some) P β s →
    (∀ i ∈ D, ∃ V, Spread G (r ∘ some) D P T K (d * level β t ^ 2) b i V) →
    Local (Weak.ghost G S hh) r D (some ∘ P) T K (d * level β t ^ 2) b := by
  intro G P T hp hu hsp
  refine lift_local hr (a.physical hd hb ht hD hs hK hk h₂
    (subset_injective hp.position h₃ h₄) ?_ hsp)
  exact fun u h₅ v h₆ => (response_mono G h₁ (P u) (P v)).trans (hu u (h₄ h₅) v (h₄ h₆))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
