module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfContraction

/-! # The vector of a half-space reading

The pairing identity for products extends first to linear combinations and
then to limits in square mean. The norm of a vector is at most the norm of its
reading, so each reading of the open half space has a vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open Critical.Rotation (Reflected half)
open Critical.Reconstruction (offsets)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open Scaling.FirstZero (RegularLaw)
open Recovery.Strong.Magnetic (info)
open Planar.Current.Lattice.Unique
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Window (raw)
open Stress.Multiple.Expansion.Window (Block)
open QFTInfra.WightmanAxiom (JointDistribution)
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {i : Fin 3}
    (hm : RegularLaw μ) (hw : Reconstructs μ M W) (h : Reflected M (coordinateFieldMirror i))

/-- Products together with their reflection vectors. -/
def generators : Set (Space μ × h.gram.Space) :=
  {p | ∃ (a : Block) (ha : Within (side i) a),
    p = (raw hm.products a, h.gram.vector (word a ha))}

/-- Readings together with their reflection vectors. -/
def graph : Submodule ℝ (Space μ × h.gram.Space) :=
  (Submodule.span ℝ (generators hm h)).topologicalClosure

variable (v : offsets (coordinateFieldMirror i).reflect (half (coordinateFieldMirror i)))

/-- The pairing identity at one displacement. -/
def Agree (p q : Space μ × h.gram.Space) : Prop :=
  ⟪p.2, h.translate v q.2⟫_ℂ =
    ((⟪lift hm hw (mirror i) p.1, lift hm hw (shift (-v.val)) q.1⟫_ℝ : ℝ) : ℂ)

private theorem agree_left (q : Space μ × h.gram.Space)
    (hq : ∀ p ∈ generators hm h, Agree hm hw h v p q) :
    ∀ p ∈ graph hm h, Agree hm hw h v p q := by
  intro p hp
  have hp' : p ∈ closure (Submodule.span ℝ (generators hm h) : Set (Space μ × h.gram.Space)) := hp
  refine closure_minimal (t := {p | Agree hm hw h v p q}) (fun p hp => ?_) ?_ hp'
  · induction hp using Submodule.span_induction with
    | mem p hp => exact hq p hp
    | zero => simp [Agree]
    | add p r _ _ hp hr =>
      change ⟪p.2 + r.2, _⟫_ℂ = ((⟪lift hm hw (mirror i) (p.1 + r.1), _⟫_ℝ : ℝ) : ℂ)
      rw [inner_add_left, map_add, inner_add_left, Complex.ofReal_add]
      exact congrArg₂ (· + ·) hp hr
    | smul c p _ hp =>
      change ⟪c • p.2, _⟫_ℂ = ((⟪lift hm hw (mirror i) (c • p.1), _⟫_ℝ : ℝ) : ℂ)
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, map_smul, real_inner_smul_left,
        Complex.ofReal_mul]
      exact congrArg₂ (· * ·) (Complex.conj_ofReal c) hp
  · exact isClosed_eq (by fun_prop) (Complex.continuous_ofReal.comp
      (((lift hm hw (mirror i)).continuous.comp continuous_fst).inner continuous_const))

private theorem agree_right (p : Space μ × h.gram.Space)
    (hq : ∀ q ∈ generators hm h, Agree hm hw h v p q) :
    ∀ q ∈ graph hm h, Agree hm hw h v p q := by
  intro q hq'
  have hq₀ : q ∈ closure (Submodule.span ℝ (generators hm h) : Set (Space μ × h.gram.Space)) := hq'
  refine closure_minimal (t := {q | Agree hm hw h v p q}) (fun q hq' => ?_) ?_ hq₀
  · induction hq' using Submodule.span_induction with
    | mem q hq' => exact hq q hq'
    | zero => simp [Agree]
    | add q r _ _ hq hr =>
      change ⟪_, h.translate v (q.2 + r.2)⟫_ℂ =
        ((⟪_, lift hm hw (shift (-v.val)) (q.1 + r.1)⟫_ℝ : ℝ) : ℂ)
      rw [map_add, inner_add_right, map_add, inner_add_right, Complex.ofReal_add]
      exact congrArg₂ (· + ·) hq hr
    | smul c q _ hq =>
      change ⟪_, h.translate v (c • q.2)⟫_ℂ =
        ((⟪_, lift hm hw (shift (-v.val)) (c • q.1)⟫_ℝ : ℝ) : ℂ)
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, inner_smul_right, map_smul,
        real_inner_smul_right, Complex.ofReal_mul]
      exact congrArg₂ (· * ·) rfl hq
  · exact isClosed_eq (continuous_const.inner ((h.translate v).continuous.comp continuous_snd))
      (Complex.continuous_ofReal.comp (continuous_const.inner
        ((lift hm hw (shift (-v.val))).continuous.comp continuous_fst)))

theorem agree {p q : Space μ × h.gram.Space} (hp : p ∈ graph hm h) (hq : q ∈ graph hm h) :
    Agree hm hw h v p q := by
  refine agree_left hm hw h v q (fun p hp => agree_right hm hw h v p (fun q hq => ?_) q hq) p hp
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  exact word_pair hm hw h ha hb v

include hw in
theorem norm_vector {p : Space μ × h.gram.Space} (hp : p ∈ graph hm h) : ‖p.2‖ ≤ ‖p.1‖ := by
  have he := agree hm hw h 0 hp hp
  rw [Agree, h.translate_zero, inner_self_eq_norm_sq_to_K] at he
  have hr : ‖p.2‖ ^ 2 = ⟪lift hm hw (mirror i) p.1, lift hm hw
      (shift (-(0 : offsets (coordinateFieldMirror i).reflect
        (half (coordinateFieldMirror i))).val)) p.1⟫_ℝ := by
    exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans he)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hr.trans_le ?_)
  refine (real_inner_le_norm _ _).trans_eq ?_
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map, sq]

include hw in
/-- Every reading of the half space has a reflection vector. -/
theorem exists_vector {F : Space μ} (hF : F ∈ regionSpace hm.products (side i)) :
    ∃ x, (F, x) ∈ graph hm h := by
  have hspan : ∀ G ∈ Submodule.span ℝ {P | ∃ a : Block, Within (side i) a ∧
      P = raw hm.products a}, ∃ x, (G, x) ∈ graph hm h := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨a, ha, rfl⟩ := hG
      exact ⟨_, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
    | zero => exact ⟨0, Submodule.zero_mem _⟩
    | add G H _ _ hG hH =>
      obtain ⟨x, hx⟩ := hG
      obtain ⟨y, hy⟩ := hH
      exact ⟨x + y, Submodule.add_mem _ hx hy⟩
    | smul c G _ hG =>
      obtain ⟨x, hx⟩ := hG
      exact ⟨c • x, Submodule.smul_mem _ c hx⟩
  obtain ⟨g, hg, hl⟩ := mem_closure_iff_seq_limit.mp hF
  choose x hx using fun n => hspan (g n) (hg n)
  have hc : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq ε hε
    refine ⟨N, fun m hm' n hn => ?_⟩
    refine lt_of_le_of_lt ?_ (hN m hm' n hn)
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_vector hm hw h (Submodule.sub_mem _ (hx m) (hx n))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y, (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hl.prodMk_nhds hy)
    (Eventually.of_forall hx)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
