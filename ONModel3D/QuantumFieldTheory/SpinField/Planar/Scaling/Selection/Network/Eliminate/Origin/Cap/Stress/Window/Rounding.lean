module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Cells

/-! The rounding error vanishes along ordinary sequences before restriction
to a particular ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured axialUnit)
open Planar.Stress.Fixed (Observable)
open Planar.Stress (position)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R A K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Collision (cell)

def pull (m : Mesh ν F p Q R) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) : Mesh ν F p Q R where
  spacing := m.spacing ∘ k
  radius := m.radius ∘ k
  site := m.site ∘ k
  vanishing := (show Tendsto (fun i => (m.spacing i).val) atTop (𝓝 0) from m.vanishing).comp hk
  law := m.law.comp hk
  scale := m.scale.comp hk
  tracks := fun v hv => (m.tracks v hv).comp hk

theorem pull_input (hX : Input m X A) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Input (pull m hk) (X ∘ k) A :=
  ⟨hk.eventually hX.finite,hk.eventually hX.inside,hk.eventually hX.price⟩

theorem rounded_tracks {a : ℕ → Spacing} (ha : Vanishing a)
    {y : ℕ → Point 2} {x : Point 2} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun i => position (a i) (cell (a i) (y i))) atTop (𝓝 x) :=
  hy.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => by
    rw [dist_comm]
    exact Collision.rounded_dist (a i) (y i)) ha)

variable (hS : IsRawField F) (hp : p ≠ 0) (hw : Measured ν F p)
    (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ) (hΔ : 0 ≤ Δ)
    (hR : 0 < R) (hA : 0 ≤ A) (hX : Input m X A)
include hS hp hw hQ hs s hΔ hR hA hX

theorem rounding_error (hν : IsFreeBoundaryState betaChi ν) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Free₀ R x) :
    Tendsto (fun q : ℕ × Config 2 n => wordAt hν (m.spacing q.1) (X q.1) l
      (cell (m.spacing q.1) ∘ q.2) - sampled hν m X (monic l x) q.1)
        (atTop ×ˢ 𝓝 x) (𝓝 0) := by
  refine tendsto_iff_seq_tendsto.mpr fun q hq => ?_
  have hk : Tendsto (fun j => (q j).1) atTop atTop := tendsto_fst.comp hq
  have hy : Tendsto (fun j => (q j).2) atTop (𝓝 x) := tendsto_snd.comp hq
  have hi := pull_input hX hk
  rw [tendsto_iff_ultrafilter]
  intro V hV
  obtain ⟨K',L,c⟩ := exists_carrier hν hS hp hQ hR hA hi hV
  have h₁ := follows hS hp hw hQ hs s hΔ hR hA hi hV c l hx
    (z := fun j => cell (m.spacing (q j).1) ∘ (q j).2)
    (fun r => rounded_tracks (pull m hk).vanishing (tendsto_pi_nhds.mp hy r))
  have h₂ := c.limit _ (clean_monic l hx.1 hx.2)
  have h := h₁.sub h₂
  rw [sub_self] at h
  exact h

theorem rounded_limit (hU : (U : Filter ℕ) ≤ atTop)
    (c : Carrier hν m X U K Λ) (l : Fin n → Fin 2) {x : Config 2 n} (hx : Free₀ R x) :
    Tendsto (fun q : ℕ × Config 2 n => wordAt hν (m.spacing q.1) (X q.1) l
      (cell (m.spacing q.1) ∘ q.2)) ((U : Filter ℕ) ×ˢ 𝓝 x) (𝓝 (Λ (monic l x))) := by
  have h₁ := (rounding_error hS hp hw hQ hs s hΔ hR hA hX hν l hx).mono_left
    (Filter.prod_mono hU (le_refl _))
  have h₂ := (c.limit _ (clean_monic l hx.1 hx.2)).comp
    (tendsto_fst (f := (U : Filter ℕ)) (g := 𝓝 x))
  have h := h₁.add h₂
  rw [zero_add] at h
  exact h.congr fun _ => sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
