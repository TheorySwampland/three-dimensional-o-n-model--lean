module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Symmetric
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Retain a positive stability radius after choosing the
frequency. The contraction on the entire neighborhood is uniform
in the block width, as are the tighter estimates on actual visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Letter.Restart.Symmetry (Group3 Arranged Adapted Invariant site site_add site_box bits)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {μ : FieldLaw 2} {Δ : ℝ} {c : Spacing}
    {A : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d : ℝ} (h : Tag.Fits ν ε f R e d)

theorem neighborhood (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot)
    (hψ : Pack.Probe (μ.map fun ω => c.val • ω) ψ) (hi : Invariant ψ) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ n : ℕ, ∃ g : ↥(box n) → RealTest,
      Arranged g ∧ (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
      (∀ m k : ℕ, ∀ᶠ L in joint hν S p μ c,
        Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L)) ∧
      ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
        Recovery.Letter.Restart.Mask.Contract hν S (μ.map fun ω => c.val • ω)
          Δ ψ f R e freq δ t g m ∧
        (∀ k : ℕ, ∀ᶠ L in joint hν S p μ c,
          Tag.Match ν (min d (δ/2)) (row h ψ freq g m z t L k)
            (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m k) L))) ∧
        Adjacent h ψ freq g m z t (joint hν S p μ c) := by
  obtain ⟨K,B,D,α,C,hr,hg⟩ := rate hν
  obtain ⟨hΔ₀,hΔ₁⟩ := dimension hν hS hp hμ hΔ
  have hπ : Sphere.Positive (μ.map fun ω => c.val • ω) Δ :=
    Sphere.positive_map (Sphere.positive hν hS hp hμ hΔ) c.val
  obtain ⟨a,ha,href⟩ := Sphere.magnetic_reference hν hS hp hμ hΔ (scales hΔ) hπ hψ
  obtain ⟨u,hu,hn⟩ := Recovery.Letter.Restart.Mask.contract hr hg Current.bounded_twist hS
    (Sphere.conformal_map hΔ c.val) hπ (by linarith only [hΔ₀]) hΔ₁
    hψ (Sphere.magnetic_square hν hS hp hμ c ψ) ha href f h.channel_stable h.analytic
  obtain ⟨v,hv,hm⟩ := Recovery.Letter.Restart.Mask.precise h hr hg Current.bounded_twist
    hψ.positive hψ.nonneg
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 ≤ 2) hΔ₁
  refine ⟨min u v,lt_min hu hv,fun freq hf hf' => ?_⟩
  obtain ⟨δ,T,hδ,hT,hstep⟩ := hn freq hf (hf'.trans (min_le_left _ _))
  obtain ⟨t,ht,ht₁,ht₂,hpass⟩ := hm freq hf (hf'.trans (min_le_right _ _)) (δ/2) T (half_pos hδ) hT
  obtain ⟨n,g,hrg,hg',ha'⟩ := prepared hν hS hp hμ hΔ hc hψ hi ht ht₁
  refine ⟨δ,hδ,t,ht,ht₁,n,g,hrg,hg',ha',?_⟩
  filter_upwards [hstep t ht ht₂ g,hpass g] with m h₁ h₂
  intro z
  have hi := h₂ (ha' m)
  exact ⟨h₁,hi,
    adjacent h hν hS hp hμ hΔ hc hψ.interior freq g m t (ha' m)
      (fun k => (hi k).mono fun _ hx => hx.mono ((min_le_right _ _).trans (half_le_self hδ.le))) h₁⟩

variable {η : ℝ}

/-- The tolerance is requested before choosing the alphabet or
the odd side length. Every finite restart stays inside half the
contraction neighborhood, leaving room for perturbations. -/
theorem stable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hη : 0 < η) :
    ∃ (ε : ℝ) (c : Spacing) (q r : ℕ) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (_ : Nonempty A) (f : Piece.Row q r → RealTest)
      (R : Tag.Vector (Piece.Row q r) → Law A) (e : Tag.Gain) (d : ℝ)
      (h : Tag.Fits ν ε f R e d) (ρ : Group3 →* Equiv.Perm A),
      Adapted f R ρ ∧ 0 < ε ∧ ε ≤ η ∧ (joint hν S p μ c).NeBot ∧
      ∃ ψ : RealTest, Pack.Probe (μ.map (fun ω => c.val • ω)) ψ ∧ Invariant ψ ∧
      ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ n : ℕ, ∃ g : ↥(box n) → RealTest,
        Arranged g ∧ (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
        (∀ m k : ℕ, ∀ᶠ L in joint hν S p μ c,
          Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L)) ∧
        ∀ᶠ m : ℕ in atTop,
          let z := (width m:ℝ)^Δ
          let K := channel ψ f R e freq g m z t
          (0 : Site) ∉ K.cell ∧ Mixing.Interior K ∧
          Recovery.Letter.Restart.Mask.Contract hν S (μ.map fun ω => c.val • ω)
            Δ ψ f R e freq δ t g m ∧
          (∀ k : ℕ, ∀ᶠ L in joint hν S p μ c,
            Tag.Match ν (min d (δ/2)) (row h ψ freq g m z t L k)
              (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m k) L))) ∧
          Adjacent h ψ freq g m z t (joint hν S p μ c) ∧
          ∃ (T : Table (A × Tag.Bits)) (u : Letters (A × Tag.Bits))
            (hu : Stationary K T u), Mixing.Bound u 4200 ∧ Nonempty (Estimates hu.fixed) ∧
            Visits ν η (K := K) interior u ∧
            (∀ V x, Tendsto (fun j => entries (K.push^[j] ((reader h ψ freq).sensor.draw
              (μ.map (fun ω => c.val • ω)))) V x) atTop (𝓝 (T V x))) ∧
            ∃ U : Layer.Cubic Group3 K u, (∀ v, U.site v = site v.1) ∧
              ∀ v, U.letter v = bits ρ v := by
  obtain ⟨γ,hγ,hpred⟩ := Terminal.prediction hν hS hμ hΔ
  obtain ⟨ε,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,ρ,ha,hε,hε',hc,ψ,hψ,hi,_⟩ :=
    symmetric hν hS hp hμ hΔ (lt_min hγ hη)
  have hη' := hε'.trans (min_le_right _ _)
  obtain ⟨u,hu₀,ht⟩ := neighborhood h hν hS hp hμ hΔ hc hψ hi
  refine ⟨ε,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,ρ,ha,hε,hη',hc,ψ,hψ,hi,u,hu₀,
    fun freq hf hfu => ?_⟩
  obtain ⟨δ,hδ,t,ht₀,ht₁,n,g,hrg,hg,hready,hm⟩ := ht freq hf hfu
  refine ⟨δ,hδ,t,ht₀,ht₁,n,g,hrg,hg,hready,?_⟩
  filter_upwards [hm] with m hm'
  intro z K
  have hv := visits hν hS hp hμ hΔ hc m
  obtain ⟨T,hT⟩ := limit h ψ freq g m z t hν hS hψ.interior (hv 0).1.1 (hv 1).1.1 hm'.2.2
  have hmch := matched h ψ freq g m z t hν hS hψ.interior
    (fun k => (hm'.2.1 k).mono fun _ hx => hx.mono (min_le_left _ _))
  let _ : TopologicalSpace (A × Tag.Bits) := ⊥
  have : DiscreteTopology (A × Tag.Bits) := ⟨rfl⟩
  have : BorelSpace (A × Tag.Bits) := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  have hk : Mixing.Interior K := interior
  let U := reader h ψ freq
  have ht := tight h freq hψ.interior
  have hv : Tendsto (fun L => law ν S (boxUnit hν) (mesh L)) (joint hν S p μ c)
      (𝓝 (μ.map (fun ω => c.val • ω))) := tendsto_comap.mono_left inf_le_right
  have hs := (regular h ψ freq).samples ht hS (R := id) hv
  have hw := (Tagged.stable h freq hψ.interior hν hS).passes hmch
  have hhom : Homogeneous (U.sensor.draw (μ.map fun ω => c.val • ω)) := by
    rw [← draw_rescale]
    exact homogeneous hΔ _
  obtain ⟨v,hu,_⟩ := K.stationary_of_iterate hhom hT
  have he := hT
  rw [← hu.table] at he
  have hall : Visits ν ε hk v := fun t j hj => hs.visits hk he (hw j hj) t
  have h₁ : Visits ν γ hk v :=
    fun t j hj => Separation.relax (hall t j hj) (hε'.trans (min_le_left _ _))
  have h₂ : Visits ν η hk v :=
    fun t j hj => Separation.relax (hall t j hj) hη'
  let C : Layer.Cubic Group3 K v :=
    { site := site.comp (MonoidHom.fst _ _)
      letter := bits ρ
      add := fun w => site_add w.1
      cube := fun w => site_box w.1
      rule := kernel ha hi hrg e freq m z t
      law := fun w => invariant_limit (K := K) (kernel ha hi hrg e freq m z t w)
        (invariant_initial h ha hi hν hS hμ hΔ c.val freq w) he }
  rw [← draw_rescale] at he
  have hu' := (ht.rescale c).local
  obtain ⟨E,_⟩ := hpred hk hu.fixed hu' he h₁
  exact ⟨omitted,hk,hm'.1,hm'.2.1,hm'.2.2,T,v,hu,
    (hu'.bound hν hS hμ hΔ).iterate (by norm_num) hk (width_pos _) he,
    ⟨E⟩,h₂,hT,C,fun _ => rfl,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit
end
