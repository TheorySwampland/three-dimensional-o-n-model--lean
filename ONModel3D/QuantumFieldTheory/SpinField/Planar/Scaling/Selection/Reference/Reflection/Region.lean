module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Tail
import Mathlib.Topology.MetricSpace.Thickening

/-! The same cutoff works for all windows compactly contained in an
open half. Its radius is depth squared times the intermediate cell size.
The geometry may be spherical or Euclidean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection

open Filter Set Metric Real
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    {T : ∀ n, Tilt (Ω n)}

/-- Reflection-equivariant centers and a single test-independent cutoff.
The distance estimate for the retained pairs is in the original metric. -/
structure Region (X : Type*) [MetricSpace X]
    (P : ∀ n, Cut (T n)) (R : ∀ n, Split (T n)) where
  half : Set X
  isOpen : IsOpen half
  center : ∀ n, Fin (T n).size → X
  radius : ℕ → ℝ
  pos : ∀ n, 0 < radius n
  width : Tendsto (fun n : ℕ => (n:ℝ)^2 * radius n + radius n) atTop (𝓝 0)
  side : ∀ n i, center n i ∈ half → i ∈ (R n).side
  cut : ∀ n i j, (P n).keep i j ↔ dist (center n i) (center n j) ≤ (n:ℝ)^2 * radius n
  pair : ∀ n, Function.Involutive (R n).pair
  flip : ∀ n, Function.Involutive (R n).flip
  isometry : ∀ n i j, dist (center n ((R n).pair i)) (center n ((R n).pair j)) =
    dist (center n i) (center n j)

namespace Region

variable {X : Type*} [MetricSpace X] {P : ∀ n, Cut (T n)} {R : ∀ n, Split (T n)}
    (D : Region X P R)

/-- A source piece vanishes unless its own cell meets the support.
As an observable it reads only its output cell. -/
def Local (f : SpinTest 2) : Prop :=
  ∃ K : Set X, IsCompact K ∧ K ⊆ D.half ∧
    ∀ᶠ n in atTop, ∀ i j,
      (∀ x, (P n).piece i j x f ≠ 0 → ∃ y ∈ K, dist (D.center n j) y ≤ D.radius n) ∧
      (i ∈ (R n).side → ∀ x y, (R n).agree x y → (P n).piece i j x f = (P n).piece i j y f)

theorem supported {f : SpinTest 2} (h : D.Local f) :
    ∀ᶠ n in atTop, (P n).Supported (R n) f := by
  obtain ⟨K, hk, hs, he⟩ := h
  obtain ⟨δ, hd, hu⟩ := hk.exists_cthickening_subset_open D.isOpen hs
  filter_upwards [he, D.width.eventually_le_const hd] with n hn hw
  intro i j hij
  refine ⟨(hn i j).2, fun hi x => ?_⟩
  by_contra hne
  obtain ⟨y, hy, hd'⟩ := (hn i j).1 x hne
  apply hi
  exact D.side n i (hu (mem_cthickening_of_dist_le _ y δ K hy
    ((dist_triangle _ (D.center n j) _).trans
      ((add_le_add ((D.cut n i j).mp hij) hd').trans hw))))

theorem visible {f g : SpinTest 2} (h : D.Local f)
    (he : ∀ᶠ n in atTop, ∀ i j x, (P n).piece i j ((R n).flip x) f =
        (P n).piece ((R n).pair i) ((R n).pair j) x g) :
    ∀ᶠ n in atTop, ((P n).split (R n)).Visible f g := by
  filter_upwards [D.supported h, he] with n hs hn
  refine hs.visible (D.flip n) (D.pair n) (fun i j => ?_) (fun i j _ => hn i j)
  rw [D.cut, D.cut, D.isometry]

/-- Spatial exponential decay is evaluated only outside the cutoff. -/
def Decays (p : Seminorm ℝ (SpinTest 2)) (A τ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ f, p f ≤ 1 → ∀ x i j, |(P n).piece i j x f| ≤
    A * exp (-τ * (dist (D.center n i) (D.center n j) / D.radius n))

theorem tail {p : Seminorm ℝ (SpinTest 2)} {A τ : ℝ}
    (h : D.Decays p A τ) (hA : 0 ≤ A) (ht : 0 < τ) :
    ∀ᶠ n in atTop, ∀ f, p f ≤ 1 → ∀ x i j, ¬ (P n).keep i j →
      |(P n).piece i j x f| ≤ A * exp (-τ * (n:ℝ)^2) := by
  filter_upwards [h] with n hn
  intro f hf x i j hcut
  have hd := (lt_div_iff₀ (D.pos n)).mpr (lt_of_not_ge (mt (D.cut n i j).mpr hcut))
  exact (hn f hf x i j).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd.le (neg_nonpos.mpr ht.le))) hA)

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection
