module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Fourth

/-! One terminal lookup passes both the full-state and local free tests.
The box and the required entry accuracy are fixed before the lookup. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single

open Critical Filter MeasureTheory NonGaussian
open Recovery.Letter Recovery.Letter.Restart Recovery.Layer.Match
open Recovery.Layer.Band.Tree (one combine)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {ν : State} {ψ : RealTest} {e : Tag.Gain} {f : I → RealTest}
    {R : Tag.Vector I → Law A} {η δ lo hi s₀ s₁ Δ freq K T : ℝ}

/-- The estimate holds in any free ambient volume with room for the local test. -/
def Near (η : ℝ) {A : Type} [Fintype A] {L : ℕ} (P Q : Sensor A 0 L) : Prop :=
  ∀ {π : State} {i : Site}, Stair.Region π 0 L i →
    (∫ σ, P.distance Q i σ ∂π.toMeasure) ≤ η

theorem Near.refl {L : ℕ} (P : Sensor A 0 L) (hη : 0 ≤ η) : Near η P P := by
  intro π i _
  simpa only [Sensor.distance,sub_self,abs_zero,Finset.sum_const_zero,integral_zero] using hη

theorem Near.mono {L : ℕ} {P Q : Sensor A 0 L} (h : Near η P Q) (hη : η ≤ δ) :
    Near δ P Q := fun hπ => (h hπ).trans hη

def Passes (ν : State) (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (hR : ∀ a, Continuous fun x => (R x).mass a) (e : Tag.Gain) (freq : ℝ)
    (g : J → RealTest) (m : ℕ) (z t η δ s₀ s₁ : ℝ)
    (D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)) : Prop :=
  ∀ {L : ℕ} {P : Sensor (A × Tag.Bits) 0 L}, Tag.Ready ν s₀ s₁ g m z t L →
    Stair.Marked ν ψ e.val freq δ P Tag.mark (Tag.average P) →
    Tag.Match ν η (one P m (Lookup.update ψ f g m z D)).output
      (Tag.ideal ν ψ f R hR e freq (combine m L)) ∧
    Near η (one P m (Lookup.update ψ f g m z D)).output
      (Tag.ideal ν ψ f R hR e freq (combine m L))

theorem pass (hν : IsFreeBoundaryState betaChi ν) (hR : ∀ a, Continuous fun x => (R x).mass a)
    (h : Stair.Uniform ν ψ e.val freq δ lo hi) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) (hK : Draw.Stable (Tag.channel e R freq) K)
    (hΔ : Δ < 3) (hη : 0 < η) (hT : 0 < T) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ T ∧
      ∀ {J : Type} [Fintype J] (g : J → RealTest), ∃ H > (0:ℝ), ∃ ξ > (0:ℝ),
      ∀ (D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)) {B : ℝ},
        Draw.Stable D B →
        (∀ x, ‖x‖ ≤ H → ∀ a, |(D x).mass a - (Normalize.table J t (Tag.channel e R freq) x).mass a| ≤ ξ) →
        ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
          Passes ν ψ f R hR e freq g m z t η δ s₀ s₁ D := by
  obtain ⟨M,hm,hM⟩ := Stair.main_bound hν (Tag.menu ψ f)
  have he := half_pos (half_pos hη)
  obtain ⟨t,ht,ht',ht₀,hq⟩ := Precision.choose hK hm hlo hhi hs₀ hs₁
    (half_pos (half_pos he)) hT
  refine ⟨t,ht,ht',ht₀,?_⟩
  intro J _ g
  obtain ⟨V,hV,hv⟩ := Normalize.Coin.Pair.fourth hν (Tag.menu ψ f) g Prod.snd
  obtain ⟨H,hH,ξ,hξ,hd⟩ := transfer J hK hlo hhi hs₀ hs₁ ht ht' hV he hq
  refine ⟨H,hH,ξ,hξ,?_⟩
  intro D B hD hnear
  obtain ⟨κ,hκ,hdet⟩ := hd D hD hnear
  obtain ⟨W,hw⟩ := Stair.weights (Tag.menu ψ f) g
  have hu := Filter.eventually_all.mpr fun d : Tag.Slot I J =>
    Stair.error hν (Stair.bundle (Tag.menu ψ f) g d) (hs₀.trans_le hs₁) hκ
  filter_upwards [h hD W s₁ (η/2) (half_pos hη),hu,erase_distance ψ f g hD hΔ (half_pos hη)]
    with m hm' hu' ha
  intro z l P hr hP
  obtain ⟨c,hc,hstep⟩ := hm' hr.radius hP
  have hs := (abs_of_pos (hs₀.trans_le hr.ratio.1)).trans_le hr.ratio.2
  have bound {π : State} {i : Site} (hπ : Stair.Region π 0 (combine m l) i) :
      (∫ σ, (one P m (full ψ f g m z D)).output.distance
        (Tag.ideal ν ψ f R hR e freq (combine m l)) i σ ∂π.toMeasure) ≤ η/2 := by
    refine hstep (z := z) (w := Stair.coefficient m (Tag.menu ψ f) g)
      (j := Stair.color J Prod.snd) (Q := Tag.ideal ν ψ f R hR e freq (combine m l))
      hs (hw m) hπ ?_
    refine hdet (X := Stair.total ν 0 (combine m l) (Tag.menu ψ f) g Prod.snd i)
      (Y := Stair.coarse ν 0 l m z (Tag.menu ψ f) g Prod.snd i) hc hr.ratio
      (Stair.continuous_readings ..) (Stair.continuous_coarse ..)
      (hM hπ.inside g Prod.snd) (hr.accuracy hπ) (hv hπ.inside) ?_
    exact fun d => hu' d hπ.inside hs (Stair.color J Prod.snd d)
  exact ⟨extend_match (ha P) ⟨fun _ => bound (FreeExterior.full hν _),
    fun _ _ _ _ hi => bound (Draw.reference _ _ hi)⟩,
    fun {π i} hπ => extend_distance (ha P) π i (bound hπ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single
end
