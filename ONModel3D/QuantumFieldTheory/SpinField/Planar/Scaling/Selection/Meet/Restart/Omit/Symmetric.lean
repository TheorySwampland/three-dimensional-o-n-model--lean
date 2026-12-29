module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Arranged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured

/-! Choose a single reporting alphabet and a single private
sensor. Their exact signed action persists at all finite restart depths
and on the resulting stationary law for each sufficiently large width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Threshold StatisticalMechanics StatisticalMechanics.PhaseDiagram Equator.Window
open Recovery.Letter.Restart.Symmetry (Group3 Arranged Adapted Invariant site site_add site_box bits)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ η : ℝ}

/-- The tolerance is requested before choosing the alphabet or
the odd side length. All positive powers refer to the same actual
stationary distribution. -/
theorem symmetric (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hη : 0 < η) :
    ∃ (ε : ℝ) (c : Spacing) (q r : ℕ) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (_ : Nonempty A) (f : Piece.Row q r → RealTest)
      (R : Tag.Vector (Piece.Row q r) → Law A) (e : Tag.Gain) (d : ℝ)
      (h : Tag.Fits ν ε f R e d) (ρ : Group3 →* Equiv.Perm A),
      Adapted f R ρ ∧ 0 < ε ∧ ε ≤ η ∧ (joint hν S p μ c).NeBot ∧
      ∃ ψ : RealTest, Pack.Probe (μ.map (fun ω => c.val • ω)) ψ ∧ Invariant ψ ∧
      ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ n : ℕ, ∃ g : ↥(box n) → RealTest,
        Arranged g ∧ (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
        (∀ m k : ℕ, ∀ᶠ L in joint hν S p μ c,
          Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L)) ∧
        ∀ᶠ m : ℕ in atTop,
          let z := (width m:ℝ)^Δ
          let K := channel ψ f R e freq g m z t
          (0 : Site) ∉ K.cell ∧ Mixing.Interior K ∧
          (∀ k : ℕ, ∀ᶠ L in joint hν S p μ c,
            Tag.Match ν d (row h ψ freq g m z t L k)
              (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m k) L))) ∧
          Adjacent h ψ freq g m z t (joint hν S p μ c) ∧
          ∃ (T : Table (A × Tag.Bits)) (u : Letters (A × Tag.Bits))
            (hu : Stationary K T u), Mixing.Bound u 4200 ∧ Nonempty (Estimates hu.fixed) ∧
            Visits ν η (K := K) interior u ∧
            (∀ V x, Tendsto (fun j => entries (K.push^[j] ((reader h ψ freq).sensor.draw
              (μ.map (fun ω => c.val • ω)))) V x) atTop (𝓝 (T V x))) ∧
            ∃ U : Layer.Cubic Group3 K u, (∀ v, U.site v = site v.1) ∧
              ∀ v, U.letter v = bits ρ v := by
  obtain ⟨δ,hδ,hpred⟩ := Terminal.prediction hν hS hμ hΔ
  obtain ⟨c,hc⟩ := joint_neBot hν hS hp hμ
  have hε := lt_min hδ hη
  obtain ⟨η',hη',c',hc',_,_,hg'⟩ := Thermal.Length.Remote.growth Current.bounded_twist
  have hreg : ∀ s, Charge.Regular (boxSum ν) (3/2 + η') c'⁻¹ s := by
    rw [free_unique hν (XY.freeState_free betaChi_pos.le)]
    exact hg'.regular hc'
  obtain ⟨q,r,A,fa,ma,sa,f,R,e,d,ρ,h,ha⟩ := Recovery.Letter.Restart.Symmetry.select
    hν Current.bounded_twist hη' (inv_pos.mpr hc') hreg (Ramp.Shell.average_free hν) hε
  have na := (R 0).nonempty
  obtain ⟨ψ,hψ,hi⟩ := Recovery.Letter.Restart.Symmetry.probe
    (nondegenerate_map_smul (cluster_unit hν hS hp hμ).1 c.property)
  obtain ⟨u,hu₀,ht⟩ := coherent h hν hS hp hμ hΔ hc hψ hi
  refine ⟨min δ η,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,ρ,ha,hε,min_le_right _ _,hc,ψ,hψ,hi,
    u,hu₀,fun freq hf hfu => ?_⟩
  obtain ⟨t,ht₀,ht₁,n,g,hrg,hg,hready,hm⟩ := ht freq hf hfu
  refine ⟨t,ht₀,ht₁,n,g,hrg,hg,hready,?_⟩
  filter_upwards [hm] with m hm'
  intro z K
  have hv := visits hν hS hp hμ hΔ hc m
  obtain ⟨T,hT⟩ := limit h ψ freq g m z t hν hS hψ.interior (hv 0).1.1 (hv 1).1.1 hm'.2
  have hmch := matched h ψ freq g m z t hν hS hψ.interior hm'.1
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
  have hw := (stable h freq hψ.interior hν hS).passes hmch
  have hhom : Homogeneous (U.sensor.draw (μ.map fun ω => c.val • ω)) := by
    rw [← draw_rescale]
    exact homogeneous hΔ _
  obtain ⟨v,hu,_⟩ := K.stationary_of_iterate hhom hT
  have he := hT
  rw [← hu.table] at he
  have hall : Visits ν (min δ η) hk v := fun t j hj => hs.visits hk he (hw j hj) t
  have h₁ : Visits ν δ hk v :=
    fun t j hj => Separation.relax (hall t j hj) (min_le_left _ _)
  have h₂ : Visits ν η hk v :=
    fun t j hj => Separation.relax (hall t j hj) (min_le_right _ _)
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
  exact ⟨omitted,hk,hm'.1,hm'.2,T,v,hu,
    (hu'.bound hν hS hμ hΔ).iterate (by norm_num) hk (width_pos _) he,
    ⟨E⟩,h₂,hT,C,fun _ => rfl,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit
end
