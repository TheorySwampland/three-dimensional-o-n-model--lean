module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Gibbs

/-! # The signed-permutation orbit of an invisible singlet -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

abbrev Motion := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

namespace Motion

variable (g k : Motion)

def index : Site → Site := signedPermutation g.1 (direction ∘ g.2)

def inverse : Motion := (g.1.symm, g.2 ∘ g.1.symm)

def identity : Motion := (Equiv.refl _, fun _ => true)

def product : Motion :=
  (k.1 * g.1, fun i => if g.2 i then k.2 (g.1 i) else !(k.2 (g.1 i)))

theorem compose : (g.product k).index = g.index ∘ k.index := by
  funext x i
  cases hg : g.2 i <;> cases hk : k.2 (g.1 i) <;>
    simp [product, index, signedPermutation, hg, hk, direction]

theorem one : identity.index = id := by
  funext x i
  simp [index, identity, signedPermutation, direction]

theorem cancel : g.inverse.index ∘ g.index = id := by
  funext x i
  cases h : g.2 (g.1.symm i) <;> simp [index, inverse, signedPermutation, h, direction]

theorem cancel' : g.index ∘ g.inverse.index = id := by
  funext x i
  cases h : g.2 i <;> simp [index, inverse, signedPermutation, h, direction]

def loc : Point 2 →ₗᵢ[ℝ] Point 2 where
  toFun x i := (direction (g.2 i) : ℝ) * x (g.1 i)
  map_add' x y := by funext i; simp only [Pi.add_apply, mul_add]
  map_smul' b x := by funext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm]
  norm_map' x := by
    let y : Point 2 := fun i => (direction (g.2 i) : ℝ) * x (g.1 i)
    have h (i : Fin 3) : ‖y i‖ = ‖x (g.1 i)‖ := by
      cases hg : g.2 i <;> simp [y, hg, direction]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => (h i).trans_le (norm_le_pi_norm _ _)) ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    obtain ⟨j, rfl⟩ := g.1.surjective i
    exact (h j).symm.trans_le (norm_le_pi_norm y j)

theorem location (a : Spacing) (x : Site) : position a (g.index x) = g.loc (position a x) := by
  funext i
  change _ = (direction (g.2 i) : ℝ) * position a x (g.1 i)
  simp [index, signedPermutation, position, mul_left_comm]

theorem preserves_band {y : Config 2 m} {k : ℕ} (hy : y ∈ band m k) :
    g.loc ∘ y ∈ band m k := by
  have hh (i : Fin (m+1)) : withCenter (g.loc ∘ y) i = g.loc (withCenter y i) := by
    cases i using Fin.cases <;> simp [withCenter]
  refine ⟨(pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun i => ?_,
    fun i j hij => ?_⟩
  · rw [Function.comp_apply, LinearIsometry.norm_map]
    exact (norm_le_pi_norm _ _).trans hy.1
  rw [hh i, hh j, LinearIsometry.dist_map]
  exact hy.2 i j hij

def act : Module.End ℝ (ℕ → Observable) where
  toFun f j σ := f j (σ ∘ g.index)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem act_apply (f : ℕ → Observable) (j : ℕ) (σ : SpinConfiguration 2) :
    g.act f j σ = f j (σ ∘ g.index) := rfl

theorem act_comp (f : ℕ → Observable) : g.act (k.act f) = (g.product k).act f := by
  funext j σ
  rw [act_apply, act_apply, act_apply, compose, Function.comp_assoc]

theorem act_inverse (f : ℕ → Observable) : g.inverse.act (g.act f) = f := by
  funext j σ
  rw [act_apply, act_apply, Function.comp_assoc, cancel, Function.comp_id]

def move (V : PointSource n) : PointSource n where
  X := g.act V.X
  r := V.r
  bounded j := (V.bounded j).reindex g.index
  support j := fun _ _ h => V.support j fun _ hy => h _ (signedPermutation_mem_box _ _ hy)
  shrinks := V.shrinks

theorem prediction (f : ℕ → Observable) (j r : ℕ) :
    Fixed.prediction (g.act f j) r = Fixed.prediction (f j) r :=
  prediction_signedPermutation _ _ g.1 g.2

theorem degree (h : V.Degree p) : (g.move V).Degree p := by
  simpa only [PointSource.Degree, move, prediction] using h

theorem null : (g.move V).Null ↔ V.Null := by
  simp only [PointSource.Null, move, prediction]

theorem singlet (h : V.Singlet) : (g.move V).Singlet := by
  intro j
  refine ⟨(g.move V).bounded j, ⟨_, (g.move V).support j⟩, ?_⟩
  intro O σ τ hστ
  exact (h j).orthogonal O (σ ∘ g.index) (τ ∘ g.index) (fun _ => hστ _)

theorem invisible (hν : IsFreeBoundaryState betaChi ν) (h : V.Invisible ν (magneticTests z)) :
    (g.move V).Invisible ν (magneticTests z) := by
  intro m d hd
  filter_upwards [h m d hd] with j hj b hb k hk hk' F hF
  obtain ⟨l, hl, color, x, hx, rfl⟩ := hF
  have he : pairing ν ((g.move V).X j) (spinWord z (mesh k) color x) =
      pairing ν (V.X j) (spinWord z (mesh k) color (g.inverse.index ∘ x)) :=
    integral_signedPermutation_mul (Threshold.reflected hν).1.cubic (V.bounded j)
      (spinWord_bounded ..) g.1 g.2
  rw [he]
  refine hj b hb k hk hk' _ ⟨l, hl, color, _, ?_, rfl⟩
  have he' : position (mesh k) ∘ (g.inverse.index ∘ x) =
      g.inverse.loc ∘ (position (mesh k) ∘ x) :=
    funext fun _ => g.inverse.location _ _
  rw [he']
  exact g.inverse.preserves_band hx

end Motion

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
