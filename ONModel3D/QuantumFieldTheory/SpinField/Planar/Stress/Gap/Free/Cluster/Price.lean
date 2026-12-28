module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Aligned

/-!
# The prediction of a group of point sources in one enclosing cube

The individual walls and the enclosing cube have independently prescribed
physical radii. This lets the group shrink as a whole while its internal
separations are of the same order as the cube size.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m k : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

namespace Cluster

open StatisticalMechanics
open Mesh.Grid (centered)

variable {d R U : ℝ} {b : Fin m → ι} {v : Config 2 m}

def size (n : ℕ → ℕ) (d : ℝ) (j : ℕ) : ℕ := ⌊d * n j⌋₊

def slots (Y : ι → PointSource n) (b : Fin m → ι) (j : ℕ) : Fin m → Observable :=
  fun i => (Y (b i)).X j

def grid (n : ℕ → ℕ) (v : Config 2 m) (j : ℕ) :=
  Stencil.site (mesh (n j)) ∘ v

def word (Y : ι → PointSource n) (b : Fin m → ι) (v : Config 2 m) (j : ℕ) : Observable :=
  boxWord (grid n v j) (slots Y b j)

def Price (Y : ι → PointSource n) (b : Fin m → ι) (d U : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∏ i, prediction ((Y (b i)).X j) (size n d j) ≤ U

def Spaced (v : Config 2 m) (d : ℝ) : Prop :=
  Pairwise fun i j => 10 * (d+d) < dist (v i) (v j)

theorem Spaced.inj (hv : Spaced v d) (hd : 0 < d) : Function.Injective v := by
  intro i j he
  by_contra hne
  have h : 10 * (d+d) < dist (v i) (v j) := hv hne
  rw [he, dist_self] at h
  linarith

theorem within (hn : Tendsto n atTop atTop) (hd : 0 < d) (hr : 8*d < R)
    (hv : ∀ i, ‖v i‖ < R/2) :
    ∀ᶠ j in atTop, ∀ i,
      move (grid n v j i) (box (4*size n d j)) ⊆ box (size n R j - 1) := by
  have hR : 0 < R := by linarith
  have hh := PointSource.fraction_limit hn (half_pos hR)
  have hb := (hh.add ((PointSource.fraction_limit hn hd).const_mul 4)).eventually_lt
    (PointSource.fraction_limit hn hR) (by linarith)
  have hx := Compact.representatives (mesh_vanishing.comp hn) v
  refine eventually_all.mpr fun i => ?_
  filter_upwards [hb, (tendsto_pi_nhds.mp hx i).norm.eventually_lt hh (hv i)] with j hj hx'
  refine Shell.Arm.move_subset (k := size n (R/2) j) ?_ ?_
  · rw [mem_box_norm]
    apply le_of_mul_le_mul_left _ (mesh (n j)).property
    rw [← Infinity.site_norm]
    exact hx'.le
  have hlt : size n (R/2) j + 4*size n d j < size n R j := by
    apply (Nat.cast_lt (α := ℝ)).mp
    apply (mul_lt_mul_iff_right₀ (mesh (n j)).property).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_add,mul_left_comm _ 4]
    exact hj
  omega

theorem word_bounded (Y : ι → PointSource n) (b : Fin m → ι)
    (v : Config 2 m) (j : ℕ) : IsBoundedObservable (word Y b v j) :=
  Transfer.group_bounded (fun i => (Y (b i)).bounded j) _ _

/-- No moment bound is needed on a product of fields from the same cube. -/
theorem word_price (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {b : Fin m → ι} {v : Config 2 m} {d R U : ℝ},
      0 < d → 8*d < R → (∀ i, ‖v i‖ < R/2) → Spaced v d → Price Y b d U →
        ∀ᶠ j in atTop, DependsOn (word Y b v j) (box (size n R j) : Set Site) ∧
          prediction (word Y b v j) (size n R j) ≤ C^m * U := by
  obtain ⟨C,hC,hc⟩ := WallGate.cost_inner ht
  refine ⟨C,hC,?_⟩
  intro m b v d R U hd hr hv hs hp
  have hR : 0 < R := by linarith
  have ha := Compact.eventually_apartAt (a := mesh ∘ n) (x := grid n v)
    (q := fun j _ => size n d j) (r := fun _ => d) hs
    (Compact.representatives (mesh_vanishing.comp hn) v)
    (fun _ => PointSource.fraction_limit hn hd)
  have hl := eventually_all.mpr fun i => (Y (b i)).support_fraction hd
  filter_upwards [within hn hd hr hv, ha, hl, hp, (fraction_grows hn hd).eventually_ge_atTop 2,
    (fraction_grows hn hR).eventually_gt_atTop 0] with j he ha' hl' hp' hq ht'
  have hq' : 2 ≤ size n d j := hq
  have hu (i) : DependsOn (slots Y b j i) (box (size n d j) : Set Site) :=
    dependsOn_box_mono (hl' i) ((Y (b i)).support j)
  refine ⟨?_,(Infinity.product_price ha' (fun _ => by omega) ht' he hC
    (fun _ => hc _ hq) (fun i => (Y (b i)).bounded j) hu).trans
      (mul_le_mul_of_nonneg_left hp' (by positivity))⟩
  intro ξ η hξη
  unfold word boxWord
  refine Finset.prod_congr rfl fun i _ => ?_
  refine hu i fun w hw => hξη (grid n v j i + w) ?_
  exact Critical.Cut.box_subset (Nat.sub_le _ _) (he i ((mem_move _ w).mpr
    (Critical.Cut.box_subset (by omega) hw)))

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
