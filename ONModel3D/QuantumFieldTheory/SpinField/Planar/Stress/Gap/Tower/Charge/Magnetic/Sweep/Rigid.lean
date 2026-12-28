module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Sweep.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Passive.Span

/-!
# From charges on a magnetic pair to a contour with a physical stress test

At fixed positive width only finitely many pairs occur. Each can use its
own representative of the magnetic charge. Finite linearity combines the
representatives after taking the mesh limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

namespace Sweep

open Visitor (unitShell)
open Visitor.Global (window)
open WardFlux.Single (Killing)

variable {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {σ : Fin 2 → ι} {κ τ : Fin 3 × Fin 3 → ι} {y : ι} {A : Point 2 → Tensor}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r δ : ℝ}

open Insertion.Radial (Index color)
open Class.Spin.Passive (Represents)

def OnPairs (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ : ℝ) (Y : ι → PointSource n) (H : PointSource.Collection ι)
    (κ : Face → ι) (σ : Fin 2 → ι) (y : ι) (V : Point 2 → Point 2) : Prop :=
  ∀ (c : Fin 2) (u v : Point 2), Function.Injective (![u,v,axis 2] : Config 2 3) →
    ∀ g : Point 2 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (g =ᶠ[𝓝 u] fun _ => 1) → (g =ᶠ[𝓝 v] fun _ => 1) → (g =ᶠ[𝓝 (axis 2)] fun _ => 0) →
        Represents ν z Δ (Y y) (charge H κ ![σ c,σ c,y] ![u,v,axis 2] V g)

def opened (H : PointSource.Collection ι) (κ : Face → ι) (σ : Fin 2 → ι)
    (y : ι) (V : Point 2 → Point 2) (g : Point 2 → ℝ) (Δ B : ℝ) (q : Face) (δ : ℝ) : ℝ :=
  ∑ i : Index, coeff Δ B q δ i * charge H κ (letters σ y i) (positions δ i) V g

theorem OnPairs.opened (hp : OnPairs ν z Δ Y H κ σ y V) (hr : 0 < r) (hr' : r < 1/16)
    (hi : ∀ i : Index, Inside r δ i) (B : ℝ) (q : Face) :
    Represents ν z Δ (Y y) (opened H κ σ y V (window 0 hr) Δ B q δ) := by
  refine Represents.sum Finset.univ fun i _ => ?_
  refine Represents.mul ?_ _
  rw [positions_eq]
  have hd := (hi i).distinct
  rw [positions_eq] at hd
  exact hp (color i) _ _ hd _ (Visitor.Global.scaled_smooth ..) (Visitor.Global.scaled_compact _ hr)
    (Visitor.Global.window_one hr (by rw [sub_zero]; exact (hi i).plus))
    (Visitor.Global.window_one hr (by rw [sub_zero]; exact (hi i).minus))
    ((window_isolates hr hr').there 1 one_ne_zero)

theorem opened_limit (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (hr : 0 < r) (hr' : r < 1/16) (hd : ∀ c, (Y (κ c)).Degree 3)
    (hV : ContDiff ℝ ∞ V) (hv : ∀ t : ℝ, 0 < t → ∀ x, V (t • x) = t • V x)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hδ : 0 < δ) (hi : ∀ i : Index, Inside r δ i)
    (y : ι) (Δ B : ℝ) (q : Face) :
    Tendsto (fun j =>
      (grid hn hr hr' hd (Charge.weight_continuous hV.continuous).continuousOn).integral ν
        (Y y) j (physical Δ B z (mesh (n j)) (width δ (mesh (n j))) (test q))) atTop
      (𝓝 (opened H κ σ y V (window 0 hr) Δ B q δ)) := by
  simp only [integral_split hn hr hr' hd _ ν hσ, opened]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  exact (coeff_limit hn hδ Δ B q i).mul (word_limit hn hj hr hV hv κ (letters σ y i)
    (x := fun j => placement (n j) (width δ (mesh (n j))) i) (placement_limit hn hδ i)
      (hi i).clear)

theorem rigid (hp : OnPairs ν z Δ Y H κ σ y V)
    (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (hr : 0 < r) (hr' : r < 1/16) (hd : ∀ c, (Y (κ c)).Degree 3)
    (hV : ContDiff ℝ ∞ V) (hv : ∀ t : ℝ, 0 < t → ∀ x, V (t • x) = t • V x)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (B : ℝ) (q : Face) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ P : Class.Split ν z Δ (Y y), Tendsto (fun j =>
      (grid hn hr hr' hd (Charge.weight_continuous hV.continuous).continuousOn).integral ν
        (Y y) j (physical Δ B z (mesh (n j)) (width δ (mesh (n j))) (test q))) atTop
      (𝓝 P.value) := by
  filter_upwards [self_mem_nhdsWithin, inside hr hr'] with δ hδ hi
  obtain ⟨P,hP⟩ := hp.opened hr hr' hi B q
  refine ⟨P,?_⟩
  rw [← hP]
  exact opened_limit hn hj hr hr' hd hV hv hσ hδ hi y Δ B q

end Sweep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
