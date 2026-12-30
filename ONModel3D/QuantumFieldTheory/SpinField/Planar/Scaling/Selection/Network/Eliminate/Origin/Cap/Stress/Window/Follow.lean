module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Reading

/-! The limit of an exterior word is independent of the representative
sites. Modify the mesh at finitely many points and use continuity. -/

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

def wordAt (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) (Y : Observable)
    (l : Fin n → Fin 2) (z : Fin n → Site) : ℝ :=
  ∫ σ, Y σ * ∏ j, (axialUnit hν a).val * (σ (z j)).val (l j) ∂ν.toMeasure

theorem sampled_monic (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν F p Q R)
    (X : ℕ → Observable) (l : Fin n → Fin 2) (x : Config 2 n) (i : ℕ) :
    sampled hν m X (monic l x) i = wordAt hν (m.spacing i) (X i) l (m.site i ∘ x) := by
  unfold sampled wordAt
  refine integral_congr_ae (.of_forall fun σ => congrArg (X i σ * ·) ?_)
  rw [Mesh.read, sample, monic, map_prod]
  exact Finset.prod_congr rfl fun _ _ => MvPolynomial.eval_X _

/-- A small common displacement avoids all the unshifted marks. -/
theorem avoids (x : Config 2 n) :
    ∃ y : ℝ → Config 2 n, Tendsto y (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝[>] 0, ∀ j k, y t j ≠ x k := by
  let y : ℝ → Config 2 n := fun t j d => x j d + t
  have hy : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using h₀.const_add (x j k)
  refine ⟨y,hy,eventually_all.mpr fun j => eventually_all.mpr fun k => ?_⟩
  by_cases h : x j = x k
  · filter_upwards [self_mem_nhdsWithin] with t ht
    intro he
    have h₁ : x j 0 + t = x k 0 := congrFun he 0
    rw [h] at h₁
    exact (show 0 < t from ht).ne (add_left_cancel (h₁.trans (add_zero _).symm)).symm
  · exact (tendsto_pi_nhds.mp hy j).eventually (eventually_ne_nhds h)

/-- Arbitrary paths of sites converging to separate points give the same
word as the original mesh. -/
theorem follows (hS : IsRawField F) (hp : p ≠ 0) (hw : Measured ν F p)
    (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ) (hΔ : 0 ≤ Δ)
    (hR : 0 < R) (hA : 0 ≤ A) (hX : Input m X A) (hU : (U : Filter ℕ) ≤ atTop)
    (c : Carrier hν m X U K Λ) (l : Fin n → Fin 2) {x : Config 2 n} (hx : Free₀ R x)
    {z : ℕ → Fin n → Site} (hz : ∀ j, Tendsto (fun i => position (m.spacing i) (z i j)) atTop (𝓝 (x j))) :
    Tendsto (fun i => wordAt hν (m.spacing i) (X i) l (z i)) U (𝓝 (Λ (monic l x))) := by
  classical
  let π (i : ℕ) (w : Point 2) := if h : ∃ j, x j = w then z i h.choose else m.site i w
  have hπ : Tracks m.spacing π Set.univ := by
    intro w hw'
    by_cases h : ∃ j, x j = w
    · simp only [π, dite_eq_left h]
      simpa only [h.choose_spec] using hz h.choose
    · simp only [π,dite_eq_right h]
      exact m.tracks w hw'
  let m' : Mesh ν F p Q R := { m with site := π, tracks := hπ }
  have hi : Input m' X A := ⟨hX.finite,hX.inside,hX.price⟩
  obtain ⟨K',Λ',c'⟩ := exists_carrier hν hS hp hQ hR hA hi hU
  obtain ⟨y,hy,havoid⟩ := avoids x
  have he : Λ' (monic l x) = Λ (monic l x) := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (c'.monic_tendsto hS hp hw hQ hs s hΔ l hy hx.1 hx.2)
      (c.monic_tendsto hS hp hw hQ hs s hΔ l hy hx.1 hx.2) ?_
    filter_upwards [havoid,hy.eventually ((free_open R n).eventually_mem hx)] with t ht hf
    have hc := clean_monic l hf.1 hf.2
    refine tendsto_nhds_unique_of_eventuallyEq (c'.limit _ hc) (c.limit _ hc) (.of_forall fun i => ?_)
    rw [sampled_monic,sampled_monic]
    have hm : m'.site i ∘ y t = m.site i ∘ y t := by
      funext j
      exact dite_eq_right (show ¬ ∃ k, x k = y t j from fun ⟨k,hk⟩ => ht j k hk.symm)
    rw [hm]
  rw [← he]
  refine (c'.limit _ (clean_monic l hx.1 hx.2)).congr fun i => ?_
  rw [sampled_monic]
  have hm : m'.site i ∘ x = z i := by
    funext j
    have hj : ∃ k, x k = x j := ⟨j,rfl⟩
    change π i (x j) = _
    simp only [π,dite_eq_left hj,hx.1 hj.choose_spec]
  rw [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
