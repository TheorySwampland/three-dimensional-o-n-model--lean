module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Glue

/-! Sample the two sides independently over the retained part of
the plane. A second redraw of either side has no effect. Plane
observations, including sector restrictions, are kept exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {A B K E : Set Site} {X Y : Reading} {μ : Measure Spin}

instance (μ : Measure Spin) [IsFiniteMeasure μ] (A K : Set Site) :
    IsFiniteMeasure (resample μ A K) := by unfold resample; infer_instance

def fork (A B K : Set Site) (X : Reading) := average A K (average B K X)

def twin (A B K : Set Site) (μ : Measure Spin) := resample (resample μ A K) B K

instance (μ : Measure Spin) [IsFiniteMeasure μ] (A B K : Set Site) :
    IsFiniteMeasure (twin A B K μ) := by unfold twin; infer_instance

theorem average_fixed (K : Set Site) (hd : DependsOn X A) : average A K X = X := by
  funext σ
  simp [average,paste_left A hd]

theorem fork_valid (A B K : Set Site) (hx : Valid X) : Valid (fork A B K X) :=
  average_valid _ _ (average_valid _ _ hx)

theorem fork_fixed (K : Set Site) (hd : DependsOn X (A ∩ B)) : fork A B K X = X := by
  rw [fork,average_fixed K (hd.mono Set.inter_subset_right),
    average_fixed K (hd.mono Set.inter_subset_left)]

theorem fork_swap (h : ∀ x, x ∈ A ∨ x ∈ B) (hk : K ⊆ A ∩ B) (hx : Valid X) :
    fork A B K X = fork B A K X :=
  funext fun σ => average_commute hx (show DependsOn X Set.univ from
    fun _ _ he => congrArg X (funext fun x => he x trivial))
      (fun x _ => (h x).symm) (hk.trans Set.inter_subset_left)
      (hk.trans Set.inter_subset_right) σ

theorem fork_scope (A B K : Set Site) (hd : DependsOn X E) :
    DependsOn (fork A B K X) ((E ∩ (A ∩ B)) ∪ K) := by
  refine (average_scope A K (average_scope B K hd)).mono ?_
  rintro _ (⟨⟨he,hb⟩|hk,ha⟩|hk)
  · exact .inl ⟨he,ha,hb⟩
  · exact .inr hk
  exact .inr hk

theorem integral_twin (μ : Measure Spin) [IsFiniteMeasure μ] (A B K : Set Site) (hx : Valid X) :
    (∫ σ, X σ ∂twin A B K μ) = ∫ σ, fork A B K X σ ∂μ := by
  rw [twin,integral_resample _ _ _ hx,integral_resample _ _ _ (average_valid _ _ hx)]
  rfl

theorem twin_sides (μ : Measure Spin) [IsFiniteMeasure μ] (E : Set Site)
    (h : ∀ x, x ∈ A ∨ x ∈ B) (hk : K ⊆ A ∩ B) :
    Side A B E (twin A B K μ) ∧ Side B A E (twin A B K μ) := by
  constructor
  · refine Side.plain hk fun X hx _ => ?_
    rw [integral_twin _ _ _ _ hx,integral_twin _ _ _ _ (average_valid _ _ hx),
      fork_swap h hk hx,fork_swap h hk (average_valid _ _ hx),fork,fork,
      average_fixed K (average_on (hk.trans Set.inter_subset_left) X)]
  refine Side.plain (hk.trans (Set.inter_comm A B).le) fun X hx _ => ?_
  rw [integral_twin _ _ _ _ hx,integral_twin _ _ _ _ (average_valid _ _ hx),fork,fork,
    average_fixed K (average_on (hk.trans Set.inter_subset_right) X)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
