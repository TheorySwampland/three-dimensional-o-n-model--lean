module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize

/-! # Simultaneous extraction of the full charge and translation orbit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier.Ward (Velocity)
open Shell.Visitor (Schedule)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C p : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {v : Velocity} {U U' : PointSource n}
    {hn : Tendsto n atTop atTop} {hs : Schedule Δ B z (mesh ∘ n) R C}
    {κ : Type}

/-- Choose all local charge images before the common extraction.
The choice need not be linear in the source at nonzero mesh. -/
theorem choose_step (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hm : Magnetic.Matched ν z Δ B n R) :
    ∃ F : Velocity → Seed ν z n → Seed ν z n,
      ∀ v X, Realizes ν hn hs v X.source (F v X).source := by
  have he (v : Velocity) (X : Seed ν z n) :
      ∃ Y : Seed ν z n, Realizes ν hn hs v X.source Y.source := by
    obtain ⟨p,hp⟩ := X.degree
    obtain ⟨V,hV,hd,hi,he⟩ := successor hν hS h ht hB hl hn hs hm hp X.singlet X.invisible v
    exact ⟨⟨V,⟨_,hd⟩,hV,hi⟩,he⟩
  choose F hF using he
  exact ⟨F,hF⟩

theorem orbit_step (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    {F : Velocity → Seed ν z n → Seed ν z n}
    (hF : ∀ v X, Realizes ν hn hs v X.source (F v X).source)
    (Y : κ → Seed ν z n) (v : Velocity) (a : Motion × Seed.Path Velocity × κ) :
    ∃ b, Realizes ν hn hs v (orbit (Seed.sources hν ht hn F Y) a)
      (orbit (Seed.sources hν ht hn F Y) b) := by
  obtain ⟨g,l,i⟩ := a
  let X := Seed.move hν g (Seed.descend hν ht hn F (Y i) l)
  refine ⟨(Motion.identity,(g,.inr v) :: l,i),?_⟩
  exact (hF v X).congr rfl (Seed.identity (F v X).source).symm

/-- The known stress and spin slots, the secants and every iterated
charge are chosen on one subsequence of the original lattice. The
matched tensor schedule is preserved term by term. -/
theorem extract_scheduled [Countable κ]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hm : Magnetic.Matched ν z Δ B n R) (Y : κ → Seed ν z n) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (E : Type)
      (_ : AddCommGroup E) (_ : Module ℝ E) (P : System ν z (n ∘ φ) E)
      (L : Realization P Δ B), L.radius = R ∘ φ ∧ L.bound = C ∧
      ∀ i, ∃ x, (P.source x).X = ((Y i).source.along hφ.tendsto_atTop).X := by
  obtain ⟨F,hF⟩ := choose_step hν hS h ht hB hl hn hs hm
  let U := Seed.sources hν ht hn F Y
  have hU := (Seed.family hν ht hn F Y).orbit_family hν
  obtain ⟨ι,hι,Z,θ,σ,τ,_,hd,hθ,hσ,hτ,_⟩ :=
    finite_family hν hS h ht hn hs (PointSource.zero n) ((PointSource.zero_null n).degree 0)
  obtain ⟨φ,hφ,P,H,hH,hP⟩ := extract_with hν ht hn hU hd
  let U' := fun i => (U i).along hφ.tendsto_atTop
  let V := orbit U'
  let Z' := fun a => (Z a).along hφ.tendsto_atTop
  let G := vector V
  have hp : ∀ x : span V, (P.source x).X = x.val := hP
  let T : Symmetry P := orbit_symmetry (Y := U') hp
  have hr (j) : (P.source (G j)).X = ((orbit U j).along hφ.tendsto_atTop).X := hp _
  have hc : ClosedSecant P := by
    refine ⟨_,G,span_range_vector V,?_⟩
    intro i j
    obtain ⟨k,hk⟩ := Seed.represents hν ht hn F Y i j
    exact ⟨G k,(hk.along hφ.tendsto_atTop).congr (hr j).symm (hr k).symm⟩
  have he (v : Velocity) (j) : ∃ x', Realizes ν (hn.comp hφ.tendsto_atTop)
      (Magnetic.schedule_along hs hφ.tendsto_atTop) v (P.source (G j)) (P.source x') := by
    obtain ⟨k,hk⟩ := orbit_step hν ht hn hs hF Y v j
    exact ⟨G k,(hk.along hφ.tendsto_atTop).congr (hr j).symm (hr k).symm⟩
  have hd' (a) : ∃ p, (Z' a).Degree p := (hd a).imp fun _ h => h.along hφ.tendsto_atTop
  have hθ' (a j) : (Z' (θ a)).X j = flip ((Z' a).X j) := hθ a (φ j)
  obtain ⟨L,hL,hC⟩ := of_generators hν hS h ht hB hl (hn.comp hφ.tendsto_atTop)
    (Magnetic.schedule_along hs hφ.tendsto_atTop) (hm.along hφ.tendsto_atTop) T hc
    (enlarge_degree P hd') hH (ρ := Sum.inl) (fun _ => rfl)
    (σ := Sum.inr ∘ σ) (Magnetic.spin_along hφ.tendsto_atTop hσ)
    (τ := Sum.inr ∘ τ) (Magnetic.stress_along hn hs hφ.tendsto_atTop hτ)
    (enlarge_reflect P T hθ') G (span_range_vector V) he
  refine ⟨φ,hφ,span V,inferInstance,inferInstance,P,L,hL,hC,?_⟩
  intro i
  let w : Motion × Seed.Path Velocity × κ := (Motion.identity,[],i)
  exact ⟨G w,(hr w).trans (Seed.identity ((Y i).source.along hφ.tendsto_atTop))⟩

theorem extract [Countable κ]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hn : Tendsto n atTop atTop) (Y : κ → Seed ν z n) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (E : Type)
      (_ : AddCommGroup E) (_ : Module ℝ E) (P : System ν z (n ∘ φ) E),
      Nonempty (Realization P Δ B) ∧
      ∀ i, ∃ x, (P.source x).X = ((Y i).source.along hφ.tendsto_atTop).X := by
  obtain ⟨R,C,hs,hm⟩ := Magnetic.exists_matched hν hS h ht B hn
  obtain ⟨φ,hφ,E,hg,hM,P,L,_,_,he⟩ := extract_scheduled hν hS h ht hB hl hn hs hm Y
  exact ⟨φ,hφ,E,hg,hM,P,⟨L⟩,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
