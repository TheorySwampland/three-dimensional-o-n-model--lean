module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic.Polar

/-! # Local cubic letters and their prediction coefficients -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Cubic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C p : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {c : Part} {Y Z : Local c n}

open Shell.Visitor (Schedule Uniform physical)

variable {m : ℕ} {y : Config 2 m} {q : ℕ → Fin m → Site}

open Construction.Displacement.Report (SingleBox)
abbrev Letter (n : ℕ → ℕ) := Fin 2 ⊕ (Σ c : Part, Local c n)

/-- A spin is unchanged. A cubic letter specifies its polarization and
its actual local observable at each lattice mesh. -/
def Allowed (p : ℝ) : Letter n → Prop :=
  Sum.elim (fun _ => True) (fun Z => Z.2.Degree p)

abbrev source (z : Spacing → Spacing) : Letter n → PointSource n :=
  Sum.elim (PointSource.spin z n) (fun Z => Z.2.source)

abbrev symbol : Letter n → Fin 2 ⊕ Tensor :=
  Sum.map id (fun Z => polarization Z.1)

abbrev coefficient (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) :
    Letter n → ℕ → ℝ :=
  Sum.elim (fun _ _ => 1) (fun Z => -Z.2.read ν Δ n)

abbrev projected (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ : ℝ) (Y : ∀ c, Local c n) : Letter n → PointSource n :=
  Sum.elim (PointSource.spin z n) (fun Z => ((Y Z.1).scale (-Z.2.read ν Δ n)).source)

variable {a : Letter n}

theorem degree (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (ha : Allowed p a) :
    ∃ d, (source z a).Degree d := by
  rcases a with i|⟨c,Z⟩
  · obtain ⟨D,hD,hspin⟩ := PointSource.spin_power hν hS h ht
    exact ⟨Δ,(hspin hn i 1).degree hD one_pos⟩
  exact ⟨p,(show Z.Degree p from ha).source⟩

theorem coefficient_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hv : ∀ c, Visible ν z (magneticProbe K Δ B) c p)
    (hn : Tendsto n atTop atTop) (ha : Allowed p a) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, |coefficient ν Δ a j| ≤ A := by
  rcases a with i|⟨c,Z⟩
  · exact ⟨1,one_pos,.of_forall fun _ => abs_one.le⟩
  obtain ⟨A,hA,hb⟩ := read_bounded hν hS h hB hb (hv c) hn (Z := Z) ha
  refine ⟨A,hA,?_⟩
  simpa only [coefficient,Sum.elim_inr,Pi.neg_apply,abs_neg] using hb

theorem null (Y : ∀ c, Local c n)
    (he : ∀ (c : Part) (Z : Local c n), Z.Degree p →
      (Z.perturb 1 ((Y c).scale (Z.read ν Δ n))).source.Null)
    (ha : Allowed p a) :
    ((source z a).sub (projected ν z Δ Y a)).Null := by
  rcases a with i|⟨c,Z⟩
  · refine (PointSource.null_congr ?_).mp (PointSource.zero_null n)
    funext j
    simp only [source,projected,Sum.elim_inl,PointSource.sub,sub_self,PointSource.zero]
  refine (PointSource.null_congr ?_).mp (he c Z ha)
  funext j
  simp only [source,projected,Sum.elim_inr,PointSource.sub,Local.source,Local.perturb,
    Local.scale,one_smul,Pi.neg_apply,neg_smul,sub_neg_eq_add]

theorem symbol_symm (a : Letter n) (A : Tensor) (ha : symbol a = .inr A) : A.IsSymm := by
  rcases a with i|⟨c,Z⟩
  · cases ha
  exact (Sum.inr.inj ha : polarization c = A) ▸ polarization_symm c

theorem projected_eq (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (Y : ∀ c, Local c n) (hY : ∀ c, (Y c).X = (PointSource.stress hn hs (polarization c)).X)
    (a : Letter n) (j : ℕ) :
    (projected ν z Δ Y a).X j =
      coefficient ν Δ a j • (Polar.family hn hs (symbol a)).X j := by
  rcases a with i|⟨c,Z⟩
  · exact (one_smul ℝ _).symm
  exact congrArg ((-Z.read ν Δ n j) • ·) (congrFun (hY c) j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Cubic
end
