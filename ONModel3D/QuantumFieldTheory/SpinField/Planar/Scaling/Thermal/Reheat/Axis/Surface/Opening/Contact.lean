module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Regular
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice.Transport

/-! At each regular parameter, the interior squares and the separated
exterior pieces give convergence of the conditional means. This
comparison also holds for lattice samples displaced within a collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Set Recovery Recovery.Plane
open Recovery.Plane.Transport
open Recovery.Plane.Footprint (J J_le square planeLift)
open Recovery.Plane.Contact (reached reached_of_eventually_le exceptional real_separable window
  sampledInformation planePosition collarRegion collarRegion_open eventually_collar_information
  bounded_realization sandwich recover_interior)
open UniqueCFT.Entropy.Kosaki (GermLocality)
open UniqueCFT.Entropy
open scoped RealInnerProductSpace
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Surface.Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z μ)
    {D : ℕ → MeasurableSpace Config}
    (hd : ∀ n, D n ≤ inferInstanceAs (MeasurableSpace Config))
    {E : ℝ → Set ℂ} {t : ℝ}

include r hS h

theorem exterior {E : Set ℂ}
    (hlim : ∀ k : ℕ → ℕ, StrictMono k → ∀ (C : ℝ), 0 < C →
      ∀ (W : ℕ → Config → ℝ), (∀ n, Measurable[D (k n)] (W n)) →
        (∀ n σ, |W n σ| ≤ C) →
        ∀ (f : ℕ → Lp ℝ 2 ρ), (∀ n, ⇑(f n) =ᵐ[ρ] W n ∘ π (k n)) →
        ∀ y, (∀ x : Lp ℝ 2 μ.toMeasure,
          Tendsto (fun n => ⟪embed r.field x,f n⟫) atTop (𝓝 ⟪x,y⟫)) →
            y ∈ closure (inside r E)) :
    GermLocality (embed r.field) (Recovery.Plane.Transport.record μ.toMeasure (J_le μ E))
      (fun n => Recovery.Plane.Transport.record ρ (pulled_le (r.mesh n) (hd n))) (Transport.tests μ) := by
  intro x hx k hk y hw
  obtain ⟨X,hX,he⟩ := hx
  obtain ⟨C,hc,hb⟩ := hX.bounded
  have hx' : ∀ᵐ ξ ∂ρ, |embed r.field x ξ| ≤ C :=
    (embedded r.field he).mono fun ξ hξ => by rw [hξ,← Real.norm_eq_abs]; exact hb _
  choose W hW hB hE using fun n =>
    bounded_realization (r.mesh (k n)) (hd (k n)) hc.le hx'
  exact inside_le r hS h E
    (hlim k hk C hc W hW hB _ hE y hw)

theorem transport (ht : t ∉ exceptional μ E) (ho : ∀ s < t, IsOpen (E s))
    (hlo : ∀ s < t, ∀ c δ, 0 < δ → square c δ ⊆ E s →
      ∀ x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' square c δ)) 2 μ.toMeasure,
        (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) →
          x ∈ reached r.field (fun n => pulled_le (r.mesh n) (hd n)))
    (hhi : ∀ s > t, ∀ k : ℕ → ℕ, StrictMono k → ∀ (C : ℝ), 0 < C →
      ∀ (W : ℕ → Config → ℝ), (∀ n, Measurable[D (k n)] (W n)) →
        (∀ n σ, |W n σ| ≤ C) →
        ∀ (f : ℕ → Lp ℝ 2 ρ), (∀ n, ⇑(f n) =ᵐ[ρ] W n ∘ π (k n)) →
        ∀ y, (∀ x : Lp ℝ 2 μ.toMeasure,
          Tendsto (fun n => ⟪embed r.field x,f n⟫) atTop (𝓝 ⟪x,y⟫)) →
            y ∈ closure (inside r (E s))) :
    Opening.Transports ρ b μ π G D (J μ (E t)) := by
  let _ := real_separable μ
  have hc : ∀ x, ContinuousAt (fun s => (window μ E s).starProjection x) t :=
    Classical.byContradiction ht
  refine Opening.transports (J := ⟨_,J_le μ (E t)⟩) r hd ?_
  exact sandwich (P := window μ E) (Transport.total μ) hc
    (fun s hs => recover_interior r.field _ (ho s hs) (hlo s hs))
    (fun s hs => exterior r hS h hd (hhi s hs))

section Collar

variable {L T : Finset ℂ} {d q : ℝ} {e : ℕ → ℝ}
    {p : ℕ → Sweep.Site → ℂ} {A : Fin 6 → ℕ → Set Sweep.Site}

theorem collar_transport (hr : 0 < d) (hq : 0 < q) (he : Tendsto e atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, ∀ x, dist (p n x) (planePosition (a n) x) ≤ e n)
    (hA : ∀ᶠ n in atTop, ∀ i : Fin 6,
      p n ⁻¹' collarRegion L T d q i t ⊆ A i n ∧ A i n ⊆ p n ⁻¹' closure (collarRegion L T d q i t))
    (i : Fin 6) (ht : t ∉ exceptional μ (collarRegion L T d q i))
    (hlo : ∀ s < t, ∀ c δ, 0 < δ → square c δ ⊆ collarRegion L T d q i s →
      ∀ x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' square c δ)) 2 μ.toMeasure,
        (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) → x ∈ reached r.field (fun n =>
          pulled_le (r.mesh n) (Cell.information_le (Equator.Plane.place ''
            (planePosition (a n) ⁻¹' collarRegion L T d q i s)))))
    (hhi : ∀ u > t, ∀ k : ℕ → ℕ, StrictMono k → ∀ (C : ℝ), 0 < C →
      ∀ (W : ℕ → Config → ℝ), (∀ n, Measurable[sampledInformation (a (k n))
        (collarRegion L T d q i u)] (W n)) → (∀ n σ, |W n σ| ≤ C) →
        ∀ (f : ℕ → Lp ℝ 2 ρ), (∀ n, ⇑(f n) =ᵐ[ρ] W n ∘ π (k n)) →
        ∀ y, (∀ x : Lp ℝ 2 μ.toMeasure,
          Tendsto (fun n => ⟪embed r.field x,f n⟫) atTop (𝓝 ⟪x,y⟫)) →
            y ∈ closure (inside r (collarRegion L T d q i u))) :
    Opening.Transports ρ b μ π G (fun n => Cell.information (Equator.Plane.place '' A i n))
      (J μ (collarRegion L T d q i t)) := by
  refine Opening.transport r hS h (fun _ => Cell.information_le _) ht
    (fun s _ => collarRegion_open L T d q i s) ?_ ?_
  · intro s hs c δ hδ hc x hx hb
    have hle := eventually_collar_information hr hq hs (lt_add_of_pos_right t zero_lt_one) he hp hA
    exact reached_of_eventually_le r.field _ _
      (hle.mono fun n h => MeasurableSpace.comap_mono ((h i).1)) (hlo s hs c δ hδ hc x hx hb)
  intro u hu k hk C hC W hW hb f hf y hw
  have hle := eventually_collar_information hr hq (sub_lt_self t zero_lt_one) hu he hp hA
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hk.tendsto_atTop.eventually (hle.mono fun n h => (h i).2))
  let k' (j : ℕ) := k (j+N)
  have hk' : StrictMono k' := fun _ _ h => hk (Nat.add_lt_add_right h N)
  exact hhi u hu k' hk' C hC (fun n => W (n+N))
    (fun n => (hW (n+N)).mono (hN _ (Nat.le_add_left N n)) le_rfl)
    (fun n => hb (n+N)) (fun n => f (n+N)) (fun n => hf (n+N)) y
    (fun x => (hw x).comp (tendsto_add_atTop_nat N))

end Collar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening
end
