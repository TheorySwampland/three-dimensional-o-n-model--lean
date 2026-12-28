module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Rich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Continue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel

/-! Transferred charges on a common joint limit. The off-support and
magnetic identities require only the calibrated magnetic action. The tensor
identity additionally tests the rotation of a marked stress. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace Fixed.Gap

open NonGaussian Scaling QFTInfra.CFT
open Critical.Interaction hiding radius
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open WardFlux.Single (Killing localAction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
  {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
  {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
  {m k : ℕ} {x p : Point 2} {y : Config 2 m} {l : Fin m → ι}
  {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r ρ Δ : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)}

namespace Tower.Charge.Magnetic

open Mirror

variable {w : Word ι ρ} {F J : Word ι ρ → ℝ}
  {N : ℕ} {ε : ℝ} {c : Fin N → ℝ} {u : Fin N → Word (Fin 2) ρ}

variable {a : ι} {d : Factor ℝ} {C : Factor Tensor}

theorem controlled_atom (H : PointSource.Collection ι)
    (ha : a ∈ Set.range σ ∨ a ∈ Set.range τ) (hp : ρ < p 0) (w : Word ι ρ) :
    Controlled H σ τ w (fun z =>
      H (z.length+1) (Fin.cons a z.label) (Fin.cons p z.point)) := by
  have h := controlled_reading H w (atom ha hp)
  rw [show B H (atom ha hp) = _ from funext (B_atom H ha hp)] at h
  exact h

theorem controlled_response (hj : PointSource.Joint ν Y H)
    (ha : a ∈ Set.range σ ∨ a ∈ Set.range τ) (hp : ρ < p 0)
    (w : Word ι ρ) (V : Point 2 → Point 2) (d : ℝ) (C : Tensor) :
    Controlled H σ τ w (fun z => response H τ a z.label p z.point V d C) := by
  obtain ⟨A,_,hA⟩ := configuration_bound hj ha hp (V p)
  have hf : Controlled H σ τ w (fun z => fderiv ℝ (H (z.length+1) (Fin.cons a z.label))
      (Fin.cons p z.point) (Pi.single 0 (V p))) :=
    ⟨A, fun hε ht => hA hε.le ht⟩
  unfold response
  exact (hf.add ((controlled_atom H ha hp w).mul d)).add (Controlled.sum fun i =>
    Controlled.sum fun j =>
      (controlled_atom (σ := σ) (τ := τ) (a := τ (i,j)) H (Or.inr ⟨(i,j),rfl⟩) hp w).mul (C i j / 2))

theorem negative_zero (hs : ∀ x ∈ tsupport g, ρ < x 0)
    {κ : Type} (u : Word κ ρ) (i : Fin u.length) :
    g =ᶠ[𝓝 (u.point i)] (fun _ => 0) :=
  notMem_tsupport_iff_eventuallyEq.mp (fun hi => (u.below i).not_ge (hs _ hi).le)

theorem PureZero.plane (hz : PureZero H τ σ) (hj : PointSource.Joint ν Y H)
    (hr : Rich H σ τ) : PlaneZero H τ := by
  intro r k l y V g hy hd hV hk hg hc hs
  let w : Word ι r := ⟨k,l,y,hy,hd⟩
  have hroom : ∀ x ∈ tsupport (fderiv ℝ g), room (vacant σ τ r) x := by
    intro x hx
    refine ⟨hs x (tsupport_fderiv_subset ℝ hx), ?_⟩
    rintro ⟨i,_⟩
    exact Fin.elim0 i
  have he := controlled_charge (w := w) hj (vacant σ τ r) hV hg hc hroom
  change charge H τ w.label w.point V g = 0
  rw [← vacant_observed (σ := σ) H w V g]
  refine he.zero (fun _ h => hr w h) fun z => ?_
  rw [vacant_observed]
  exact hz z.label z.distinct hV hk hg hc (negative_zero hs z)

theorem derivative_off (he : g =ᶠ[𝓝 p] fun _ => 1) : p ∉ tsupport (fderiv ℝ g) := by
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  filter_upwards [he.eventuallyEq_nhds] with z hz
  rw [hz.fderiv_eq]
  simp

theorem PureSlot.plane (h : PureSlot H τ σ a d C)
    (hj : PointSource.Joint ν Y H) (hr : Rich H σ τ)
    (ha : a ∈ Set.range σ ∨ a ∈ Set.range τ) : PlaneSlot H τ a d C := by
  intro r k l p y V g hy hd hp hV hk hg hc hs h₁
  let w : Word ι r := ⟨k,l,y,hy,hd⟩
  have hroom : ∀ x ∈ tsupport (fderiv ℝ g), room (atom ha hp) x := by
    intro x hx
    refine ⟨hs x (tsupport_fderiv_subset ℝ hx), ?_⟩
    rintro ⟨i,hi⟩
    change p = x at hi
    exact derivative_off h₁ (hi.symm ▸ hx)
  have he := controlled_charge (w := w) hj (atom ha hp) hV hg hc hroom
  have ht := controlled_response hj ha hp w V (d V p) (C V p)
  change charge H τ (Fin.cons a w.label) (Fin.cons p w.point) V g =
    response H τ a w.label p w.point V (d V p) (C V p)
  rw [← marked_observed H ha hp w V g]
  refine he.eq ht (fun _ hr' => hr w hr') fun z => ?_
  rw [marked_observed]
  exact h z.label (cons_distinct hp z) hV hk hg hc h₁ (negative_zero hs z)

end Tower.Charge.Magnetic

end Fixed.Gap

namespace Fixed.Gap

open NonGaussian Scaling QFTInfra.CFT
open Critical.Interaction hiding radius
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open WardFlux.Single (Killing localAction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
  {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
  {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
  {m k : ℕ} {x p : Point 2} {y : Config 2 m} {l : Fin m → ι}
  {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r ρ Δ : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)}

namespace Tower.Charge.Magnetic

open QFTInfra.Field.CorrelationFunction

variable {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {B : ℝ}

theorem Known.empty (hk : Known H σ τ G) (hj : PointSource.Joint ν Y H)
    (hr : Mirror.Rich H σ τ) (hs : G.IsConservedTraceless)
    (hl : WardFlux.Single.LocalLaw G K Δ) : Empty H τ :=
  LocalZero.empty (PlaneZero.localZero (PureZero.plane (hk.pureZero hs hl) hj hr) hj) hj

theorem Known.magnetic (hk : Known H σ τ G) (hj : PointSource.Joint ν Y H)
    (hn : Tendsto n atTop atTop) (hr : Mirror.Rich H σ τ) (hs : G.IsConservedTraceless)
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hl : WardFlux.Single.LocalLaw G K Δ) (he : Empty H τ) : Magnetic H τ σ Δ :=
  magnetic_of_slot hj hn fun c =>
    PlaneSlot.slot (PureSlot.plane (hk.pureMagnetic hs hG hl c) hj hr (Or.inl ⟨c,rfl⟩)) hj he

theorem Known.stress (hk : Known H σ τ G) (hj : PointSource.Joint ν Y H)
    (hn : Tendsto n atTop atTop) (hr : Mirror.Rich H σ τ) (hs : G.IsConservedTraceless)
    (ht : WardFlux.StressAction.TensorLaw G) (he : Empty H τ) : StressLaw H τ :=
  stress_of_slot hj hn fun s =>
    PlaneSlot.slot (PureSlot.plane (hk.pureTensor hs ht s) hj hr (Or.inr ⟨s,rfl⟩)) hj he

theorem Known.empty_and_magnetic (hk : Known H σ τ (Multiple.kernel ν z Δ B))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop) (hr : Mirror.Rich H σ τ) :
    Empty H τ ∧ Magnetic H τ σ Δ := by
  have hG := Multiple.kernel_spin B hν hS h
  have hg := Multiple.conformal hν hS h ht B
  have hp := Multiple.kernel_splitting hν hS h ht B
  have ht' := threePoint_of_shear h hg (hG 4) hp hB hl
  have hL : WardFlux.Single.LocalLaw (Multiple.kernel ν z Δ B) K Δ :=
    localLaw_of_mixed hν hS h hG hg hp ht'
  have he : Empty H τ := hk.empty hj hr hg.stress hL
  exact ⟨he, hk.magnetic hj hn hr hg.stress hG hL he⟩

theorem Known.laws_of_tensor (hk : Known H σ τ (Multiple.kernel ν z Δ B))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop) (hr : Mirror.Rich H σ τ)
    (hT : WardFlux.StressAction.TensorLaw (Multiple.kernel ν z Δ B)) :
    Empty H τ ∧ Magnetic H τ σ Δ ∧ StressLaw H τ := by
  obtain ⟨he,hm⟩ := hk.empty_and_magnetic hν hS h ht hB hl hj hn hr
  exact ⟨he, hm, hk.stress hj hn hr (Multiple.conformal hν hS h ht B).stress hT he⟩

end Tower.Charge.Magnetic

end Fixed.Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
