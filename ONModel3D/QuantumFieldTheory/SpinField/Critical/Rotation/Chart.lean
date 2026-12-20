module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Discrete
public import NonzeroQFT.AngularGenericTrace
public import NonzeroQFT.AngularAELimit

/-! Only configurations ordered along at least one coordinate need
pointwise values of the density. This open set and its intersection
with any one rotated copy have full Lebesgue measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Function Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (planeRotation planeRotation_orthogonal planeConfigRotation planeRotation_zero
    rotationConfigEquiv_apply ae_genericProjectedConfig measurePreserving_planeConfigRotation
    HasMeasurableSeparatedDensity)

variable {N : ℕ+} {n : ℕ}

abbrev LabelChoice (N : ℕ+) := (n : ℕ) → Fin n → Fin N

abbrev Kernel (N : ℕ+) := (n : ℕ) → (Fin n → Fin N) → Config 2 n → ℝ

def throughWord (l : Fin n → Fin N) : LabelChoice N :=
  update (β := fun m => Fin m → Fin N) (fun _ _ => ⟨0,N.pos⟩) n l

@[simp] theorem throughWord_self (l : Fin n → Fin N) : throughWord l n = l := update_self _ _ _

def Represents (M : MomentFamily N) (K : Kernel N) : Prop :=
  ∀ L : LabelChoice N, HasMeasurableSeparatedDensity (fun m => M m (L m)) (fun m => K m (L m))

def chart (n : ℕ) : Set (Config 2 n) := {x | ∃ i, Injective fun a => x a i}

theorem chart_open (n : ℕ) : IsOpen (chart n) := by
  have he : chart n = ⋃ i : Fin 3, ⋂ a : Fin n, ⋂ b : Fin n, ⋂ _ : a ≠ b,
      {x : Config 2 n | x a i ≠ x b i} := by
    ext x
    simp only [chart,mem_ofPred_eq,mem_iUnion,mem_iInter]
    exact exists_congr fun i => ⟨fun h _ _ hab => h.ne hab,fun h a b ha =>
      by_contra fun hne => h a b hne ha⟩
  rw [he]
  refine isOpen_iUnion fun i => isOpen_iInter_of_finite fun a =>
    isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_ne_fun ((continuous_apply i).comp (continuous_apply a))
    ((continuous_apply i).comp (continuous_apply b))

theorem chart_ae (n : ℕ) : ∀ᵐ x : Config 2 n ∂volume, x ∈ chart n := by
  have hi : (0 : Fin 3) ≠ 1 := by decide
  filter_upwards [ae_genericProjectedConfig n 0 1 hi] with x hx
  have ht := hx.injective_projection_or hi 0
  simp only [planeConfigRotation,rotationConfigEquiv_apply,planeRotation_zero hi,
    Matrix.one_mulVec] at ht
  exact ht.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)

theorem chart_injective {x : Config 2 n} (hx : x ∈ chart n) : Injective x := by
  obtain ⟨i,hi⟩ := hx
  exact fun _ _ he => hi (congrFun he i)

theorem chart_permute {x : Config 2 n} (hx : x ∈ chart n) (π : Equiv.Perm (Fin n)) :
    x ∘ π ∈ chart n := by
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,hi.comp π.injective⟩

structure ChartDensity (M : MomentFamily N) (K : Kernel N) : Prop where
  represents : Represents M K
  continuous : ∀ m l, ContinuousOn (K m l) (chart m)
  permutation : ∀ m l (π : Equiv.Perm (Fin m)) x, x ∈ chart m → K m (l ∘ π) (x ∘ π) = K m l x

def PlaneInvariant (K : Kernel N) (n : ℕ) : Prop :=
  ∀ (l : Fin n → Fin N) (i j : Fin 3) (hij : i ≠ j) (θ : ℝ) (x : Config 2 n),
    x ∈ chart n → planeConfigRotation i j hij θ x ∈ chart n →
      K n l (planeConfigRotation i j hij θ x) = K n l x

theorem chart_eq_of_ae {f : Config 2 n → ℝ} (hc : ContinuousOn f (chart n))
    {T : Config 2 n → Config 2 n} (ht : Continuous T)
    (he : ∀ᵐ x ∂volume, f (T x) = f x) {x : Config 2 n}
    (hx : x ∈ chart n) (hy : T x ∈ chart n) : f (T x) = f x := by
  let U := chart n ∩ (T ⁻¹' chart n)
  have ho : IsOpen U := (chart_open n).inter ((chart_open n).preimage ht)
  exact Measure.eqOn_open_of_ae_eq (f := f ∘ T) (g := f) (ae_restrict_of_ae he) ho
    (hc.comp ht.continuousOn (fun _ h => h.2)) (hc.mono inter_subset_left) ⟨hx,hy⟩

theorem PlaneInvariant.ae {K : Kernel N} (h : PlaneInvariant K n)
    (l : Fin n → Fin N) (i j : Fin 3) (hij : i ≠ j) (θ : ℝ) :
    ∀ᵐ x ∂volume, K n l (planeConfigRotation i j hij θ x) = K n l x := by
  filter_upwards [chart_ae n,(measurePreserving_planeConfigRotation i j hij θ
    ).quasiMeasurePreserving.tendsto_ae.eventually (chart_ae n)] with x hx hy
  exact h l i j hij θ x hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
