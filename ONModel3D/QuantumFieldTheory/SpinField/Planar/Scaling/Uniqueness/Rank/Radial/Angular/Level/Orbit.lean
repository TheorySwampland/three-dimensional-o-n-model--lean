module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Cone.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip.Vacuum

/-! Generate the cone after all finite sequences of flow, half-turn
and insertion. Pairwise nonnegativity on these orbits suffices for
acuteness, and the original cut approximants still serve as seeds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral (Acute)
open Thermal.Infrared
open Stress.Fusion.Odd
open Stress.Insertion
open scoped InnerProductSpace

namespace Level

variable {K : Kernel 2} {Δ : ℝ}

inductive Orbit (p : Profile K Δ) (hu : Δ ≤ 3/4) (S : Set (Copies K Δ)) :
    Copies K Δ → Prop
  | seed : ∀ v ∈ S, Orbit p hu S v
  | heat : ∀ s, UnitRadius s → ∀ v, Orbit p hu S v →
      Orbit p hu S (Double.both (flow (magneticExtension K) Δ s) (flow (magneticExtension K) Δ s) v)
  | turn : ∀ i : Fin 3, ∀ v, Orbit p hu S v →
      Orbit p hu S (Double.both (Thermal.Dose.Leg.flip K Δ i) (Thermal.Dose.Leg.flip K Δ i) v)
  | insert : ∀ {s : ℝ}, 0 < s → s < 1/4 →
      ∀ (W : Window s) {κ : Location → ℝ} (hκ : Continuous κ),
        tsupport κ ⊆ interior W.site → ∀ t, ∀ v, Orbit p hu S v →
        Orbit p hu S (p.insertion hu W hκ t v)

def cone (p : Profile K Δ) (hu : Δ ≤ 3/4) (S : Set (Copies K Δ)) : ProperCone ℝ (Copies K Δ) :=
  Double.generated {v | Orbit p hu S v}

variable {S : Set (Copies K Δ)}

theorem orbit_preserved (p : Profile K Δ) (hu : Δ ≤ 3/4)
    (hs : S ⊆ Double.skew (neutral K Δ)) : Preserved p hu (cone p hu S) := by
  constructor
  · refine Double.generated_submodule _ (Submodule.isClosed_topologicalClosure _) ?_
    intro v hv
    change Orbit p hu S v at hv
    induction hv with
    | seed v hv => exact hs hv
    | heat s hr _ _ ih => exact Double.both_mem (fun _ hx => p.flow_neutral hr hx) ih
    | turn i _ _ ih => exact Double.both_mem (fun _ hx => flip_neutral p.geometry i hx) ih
    | insert hs ht W hκ _ t _ _ ih => exact p.skew hu ⟨hs,by linarith only [ht]⟩ W hκ t ih
  · intro s hs
    exact Double.generated_map _ (Orbit.heat s hs)
  · intro i
    exact Double.generated_map _ (Orbit.turn i)
  · intro s hs ht W κ hκ hk t
    exact Double.generated_map _ (Orbit.insert hs ht W hκ hk t)

theorem orbit_acute {p : Profile K Δ} {hu : Δ ≤ 3/4}
    (ha : ∀ x, Orbit p hu S x → ∀ y, Orbit p hu S y → 0 ≤ ⟪x,y⟫_ℝ) :
    Acute (cone p hu S) :=
  Double.generated_acute ha

theorem orbit_seed (p : Profile K Δ) (hu : Δ ≤ 3/4) : S ⊆ cone p hu S :=
  fun v hv => (Double.generates {x | Orbit p hu S x}).inside (Orbit.seed v hv)

theorem cone_seeded (p : Profile K Δ) (hu : Δ ≤ 3/4) (hs : Seeded (Double.generated S)) :
    Seeded (cone p hu S) := by
  have h : Double.generated S ≤ cone p hu S := by
    have ho : S ⊆ {v | Orbit p hu S v} := fun v hv => Orbit.seed v hv
    exact ProperCone.innerDual_le_innerDual (ProperCone.innerDual_le_innerDual ho)
  constructor
  · exact fun a ha => h (hs.word a ha)
  · intro n b c
    obtain ⟨A,B,ha,hb⟩ := hs.cut n b c
    exact ⟨A,B,ha,fun j t => h (hb j t)⟩

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
