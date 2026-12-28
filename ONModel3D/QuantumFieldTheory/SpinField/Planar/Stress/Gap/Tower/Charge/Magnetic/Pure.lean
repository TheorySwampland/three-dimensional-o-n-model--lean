module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law.Definition

/-! The magnetic restriction of the joint limit fixes both the head value
and its derivative. Permutation symmetry carries the resulting action
from the head to a slot anywhere in the word. -/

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

open WardFlux.Single (LocalLaw localCharge)
open QFTInfra.Field.CorrelationFunction

variable {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {B : ℝ}

theorem localLaw_of_mixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (ht : HasStressThreePoint G Δ) : LocalLaw G K Δ := by
  have hf : WardFlux.Single.Fields G := ⟨hg.smooth,hg.stress⟩
  have ha := affine_of_splitting hν hS h hG hg hp ht
  have hq := (WardFlux.shellBound_of_limit hν hS h hG hg hp).quadraticLimit
    (by linarith [h.upper])
  intro _ l _ _ _ _ hy
  exact hf.localLaw ha hq l hy

theorem Known.magneticCharge (hk : Known H σ τ G) (hs : G.IsConservedTraceless)
    (l : Fin m → Fin 2) (hy : Function.Injective y) (V : Point 2 → Point 2) (g : Point 2 → ℝ) :
    charge H τ (σ ∘ l) y V g = localCharge G l y V g := by
  have hn : ∀ᵐ x : Point 2, ∀ i, x ≠ y i := ae_all_iff.mpr fun i => volume.ae_ne _
  unfold charge localCharge
  refine integral_congr_ae ?_
  filter_upwards [hn] with x hx
  have hd : Function.Injective (Fin.cons x y) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i,he⟩ => hx i he.symm,hy⟩
  have he : T H τ (σ ∘ l) y (weight V g x) x =
      G (m+1) (Fin.cons (.inr (weight V g x)) (.inl ∘ l)) (Fin.cons x y) :=
    hk.contract hs (.inl ∘ l) hd (weight V g x)
  rw [he, WardFlux.entry_expansion hs l hd]
  simp only [weight, WardFlux.Single.current, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def PureZero (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) (σ : Fin 2 → ι) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m} {V : Point 2 → Point 2} {g : Point 2 → ℝ},
    Function.Injective y → ContDiff ℝ ∞ V → Killing V → ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ i, g =ᶠ[𝓝 (y i)] fun _ => 0) → charge H τ (σ ∘ l) y V g = 0

theorem Known.pureZero (hk : Known H σ τ G) (hs : G.IsConservedTraceless)
    (hl : LocalLaw G K Δ) : PureZero H τ σ := by
  intro n l y V g hy hV hK hg hc h₀
  rw [hk.magneticCharge hs l hy, hl l (c := fun _ => 0) hy hV hK hg hc h₀]
  simp

theorem Known.spin (hk : Known H σ τ G)
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (l : Fin m → Fin 2) (hy : Function.Injective y) :
    H m (σ ∘ l) y = K m l y :=
  (hk (.inl ∘ l) hy).trans (hG m l y hy)

theorem Known.pureMagnetic (hk : Known H σ τ G) (hs : G.IsConservedTraceless)
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hl : LocalLaw G K Δ) (c : Fin 2) : PureSlot H τ σ (σ c) (mass Δ) 0 := by
  intro n l p y V g hy hV hK hg hc h₁ h₀
  let f : Fin (n+1) → Fin 2 := Fin.cons c l
  let w : Config 2 (n+1) := Fin.cons p y
  have hm : WardFlux.Single.Captures g w 0 := by
    refine ⟨hg, hc, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa [w] using h₁
    | succ j => simpa [w] using h₀ j
  have he : H (n+1) (σ ∘ f) =ᶠ[𝓝 w] K (n+1) f := by
    filter_upwards [(isOpen_injective_config _).mem_nhds (show Function.Injective w from hy)]
      with z hz
    exact hk.spin hG f hz
  have hlabel : Fin.cons (σ c) (σ ∘ l) = σ ∘ f := (Fin.comp_cons σ c l).symm
  rw [response, hlabel, hk.magneticCharge hs f hy, hl.isolated f hy hV hK hm]
  change localAction Δ (K (n+1) f) w V 0 =
    fderiv ℝ (H (n+1) (σ ∘ f)) w (Pi.single 0 (V p)) +
      mass Δ V p * H (n+1) (σ ∘ f) w + _
  rw [he.fderiv_eq, he.eq_of_nhds]
  simp [localAction, mass, w]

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

open WardFlux (remove swap_cons permute_mark)

variable {a : ι} {d : Factor ℝ} {C : Factor Tensor}

theorem directional_permute (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (l : Fin m → ι) (hy : Function.Injective y) (e : Equiv.Perm (Fin m))
    (v : Config 2 m) :
    fderiv ℝ (H m (l ∘ e)) (y ∘ e) (v ∘ e) = fderiv ℝ (H m l) y v := by
  let R : Config 2 m →L[ℝ] Config 2 m := LinearMap.toContinuousLinearMap {
    toFun := fun z => z ∘ e
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have he : H m (l ∘ e) ∘ R =ᶠ[𝓝 y] H m l := by
    filter_upwards [(isOpen_injective_config m).mem_nhds hy] with z hz
    exact hj.permute hn l hz e
  have hd : DifferentiableAt ℝ (H m (l ∘ e)) (R y) :=
    (hj.analytic (l ∘ e) (hy.comp e.injective)).differentiableAt
  rw [← he.fderiv_eq, fderiv_comp y hd R.differentiableAt, R.fderiv]
  rfl

theorem charge_swap (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (τ : Fin 3 × Fin 3 → ι) (l : Fin m → ι) (hy : Function.Injective y) (i j : Fin m)
    (V : Point 2 → Point 2) (g : Point 2 → ℝ) :
    charge H τ (l ∘ Equiv.swap i j) (y ∘ Equiv.swap i j) V g = charge H τ l y V g := by
  have hi : ∀ᵐ x : Point 2, ∀ t, x ≠ y t := ae_all_iff.mpr fun t => volume.ae_ne (y t)
  refine integral_congr_ae ?_
  filter_upwards [hi] with x hx
  have hd : Function.Injective (Fin.cons x y) := Fin.cons_injective_iff.mpr
    ⟨fun ⟨t,ht⟩ => hx t ht.symm,hy⟩
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have he := hj.permute hn (Fin.cons (τ (a,b)) l) hd (Equiv.swap i.succ j.succ)
  rw [swap_cons, swap_cons] at he
  exact congrArg (_ * ·) he

def atSlot (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) (l : Fin m → ι)
    (y : Config 2 m) (V : Point 2 → Point 2) (i : Fin m) (d : ℝ) (C : Tensor) : ℝ :=
  fderiv ℝ (H m l) y (Pi.single i (V (y i))) +
    d * H m l y + ∑ a, ∑ b, C a b / 2 * H m (Function.update l i (τ (a,b))) y

theorem tail_ne (i : Fin (m+1)) (j : Fin m) : Equiv.swap 0 i j.succ ≠ i :=
  fun he => Fin.succ_ne_zero j
    ((Equiv.swap 0 i).injective (he.trans (Equiv.swap_apply_left 0 i).symm))

theorem update_swap (l : Fin (m+1) → ι) (i : Fin (m+1)) (a : ι) :
    Function.update l i a ∘ Equiv.swap 0 i = Fin.cons a (remove i l) := by
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp only [Function.comp_apply, Function.update_of_ne (tail_ne i j),
      Fin.cons_succ, remove, Fin.tail]

theorem direction_swap (i : Fin (m+1)) (v : Point 2) :
    (Pi.single i v : Config 2 (m+1)) ∘ Equiv.swap 0 i = Pi.single 0 v := by
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp [tail_ne i j]

theorem response_swap (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (τ : Fin 3 × Fin 3 → ι) (l : Fin (m+1) → ι) {y : Config 2 (m+1)}
    (hy : Function.Injective y) (i : Fin (m+1)) (V : Point 2 → Point 2) (d : ℝ) (C : Tensor) :
    response H τ (l i) (remove i l) (y i) (remove i y) V d C =
      atSlot H τ l y V i d C := by
  have hd := directional_permute hj hn l hy (Equiv.swap 0 i) (Pi.single i (V (y i)))
  rw [direction_swap, permute_mark, permute_mark] at hd
  have he := hj.permute hn l hy (Equiv.swap 0 i)
  rw [permute_mark, permute_mark] at he
  rw [response, atSlot, hd, he]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  have ht := hj.permute hn (Function.update l i (τ (a,b))) hy (Equiv.swap 0 i)
  rw [update_swap, permute_mark] at ht
  exact congrArg (_ * ·) ht

theorem Slot.apply (h : Slot H τ a d C) (hj : PointSource.Joint ν Y H)
    (hn : Tendsto n atTop atTop) (l : Fin m → ι) (i : Fin m) (ha : l i = a)
    (hy : Function.Injective y) (hV : ContDiff ℝ ∞ V) (hk : Killing V)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (he : g =ᶠ[𝓝 (y i)] fun _ => 1)
    (hf : ∀ j, j ≠ i → g =ᶠ[𝓝 (y j)] fun _ => 0) :
    charge H τ l y V g = atSlot H τ l y V i (d V (y i)) (C V (y i)) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hi := hy.comp (Equiv.swap 0 i).injective
    rw [permute_mark] at hi
    rw [← charge_swap hj hn τ l hy 0 i, permute_mark, permute_mark,
      ← response_swap hj hn τ l hy i, ha]
    exact h _ hi hV hk hg hc he fun j => hf _ (tail_ne i j)

theorem magnetic_of_slot (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (h : ∀ c : Fin 2, Slot H τ (σ c) (mass Δ) 0) : Magnetic H τ σ Δ := by
  intro m l y V g i c ha hy hV hk hg hc he hf
  have ht := Slot.apply (h c) hj hn l i ha hy hV hk hg hc he hf
  simpa [atSlot, mass, localAction] using ht

theorem stress_of_slot (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (h : ∀ s : Fin 3 × Fin 3, Slot H τ (τ s) spinMass (frame s)) : StressLaw H τ := by
  intro m l y V g i s ha hy hV hk hg hc he hf
  exact Slot.apply (h s) hj hn l i ha hy hV hk hg hc he hf

end Tower.Charge.Magnetic

end Fixed.Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
