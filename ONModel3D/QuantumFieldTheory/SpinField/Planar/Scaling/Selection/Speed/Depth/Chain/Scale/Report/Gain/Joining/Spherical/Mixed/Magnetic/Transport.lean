module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Finish

/-! All words in a printed packet stay inside four current radii,
including the inverted exterior patterns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open QFTInfra.Foundation (radius)
open Atlas (change openDomain)
open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [CommRing J]
    {F : Frame κ} {v : Family} {z w : Atlas.Space} {x y : Space J}

variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    {L M : Space J →ₗ[J] J} {q : Sphere} {n i : ℕ} {B : Spacing}

omit [Fintype κ] [Algebra ℝ J] in
theorem valid_pattern {p : Network.Flow.Pattern} (hs : Mixed.Terminal.Short p) (hu : usable z w q B n)
    (hb : 1 ≤ B.val) (hi : i ≤ n) :
    Valid z w (p.at b.unit (Book.sphere B q i)) := by
  intro j
  apply hu
  refine (hs.close (Book.sphere B q i) j).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hi) q.2.property.le) (by norm_num)

omit [Fintype κ] in
theorem allowed_front (hu : usable z w q B n) (hb : 1 ≤ B.val)
    (hi : i ≤ n) (k : κ) :
    b.front J (Book.sphere B q i) k ∈ allowed J z w := by
  unfold Book.front
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have hs : Mixed.Terminal.Short (Pattern.direct j.val) :=
    fun l => (j.val.property l).2.le.trans_lt (b.small.trans_lt (by norm_num))
  exact (valid_pattern b hs hu hb hi).word

omit [Fintype κ] in
theorem allowed_rear (hu : usable z w q B n) (hb : 1 ≤ B.val)
    (hi : i ≤ n) (k : κ) :
    b.rear J (Book.sphere B q i) k ∈ allowed J z w := by
  unfold Book.rear
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have hs : Mixed.Terminal.Short (Pattern.inverted j.val) :=
    fun l => (Pattern.inverted_high j.val l).2
  exact (valid_pattern b hs hu hb hi).word

theorem Compatible.packet (h : Compatible L M z w)
    (hu : usable z w q B n) (hb : 1 ≤ B.val)
    (hx : x ∈ allowed J z w) (hi : i ≤ n+1) :
    b.packet M D B q x i = b.packet L D B q x i ∧
    b.packet L D B q x i ∈ allowed J z w := by
  induction i with
  | zero => exact ⟨rfl,hx⟩
  | succ i ih =>
    obtain ⟨he,ha⟩ := ih (Nat.le_of_succ_le hi)
    have ht := Nat.le_of_succ_le_succ hi
    have hh (k) := h.apply (allow_mul (allowed_rear b hu hb ht k) ha)
    rw [Book.packet,Book.packet,he,Book.erase,Book.erase]
    refine ⟨by simp only [hh],Submodule.sub_mem _ ha ?_⟩
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (allowed_front b hu hb ht k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end

/-! A local equality of magnetic functionals propagates through the
actual marked tree. It is never applied to labels at a pole. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open QFTInfra.Foundation (radius)
open Atlas (change openDomain)
open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [CommRing J]
    {F : Frame κ} {v : Family} {z w : Atlas.Space} {x y : Space J}

variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    {L M : Space J →ₗ[J] J} {q : Sphere} {n i : ℕ} {B : Spacing}

theorem Compatible.rule (h : Compatible L M z w) {u : Item}
    (hu : Available F z w u) (hx : x ∈ allowed J z w) :
    b.rule M D F.ratio (token J) u x = b.rule L D F.ratio (token J) u x ∧
    b.rule L D F.ratio (token J) u x ∈ allowed J z w := by
  rcases u with t|⟨y,r,k⟩
  · refine ⟨rfl,allow_mul ?_ hx⟩
    have ht : t.1 ∈ openDomain z w :=
      hu t.1 (by
        change QFTInfra.Foundation.radius (t.1-t.1) ≤ 4*t.2.1.val
        rw [sub_self,Mobius.Table.radius_zero]
        exact mul_nonneg (by norm_num) t.2.1.property.le)
    have hv : Valid z w (leaf ((t.1,t.2.1),t.2.2)) := fun _ => ht
    have he := hv.word (J := J)
    change (∏ _ : Fin 1, token J t) ∈ _ at he
    rwa [Fin.prod_univ_one] at he
  exact h.packet b D (q := (y,r)) (n := k) hu F.ratio_ge hx le_rfl

set_option maxHeartbeats 800000 in
theorem Compatible.scalar (h : Compatible L M z w) (hf : Fit F)
    (hv : Legal F.protect F.ratio.val v.2) (hh : All (Available F z w) v) :
    M (b.state M D F v) = L (b.state L D F v) := by
  obtain ⟨f,h₁,he₁⟩ := b.evaluates M D hf hv
  obtain ⟨g,h₂,he₂⟩ := b.evaluates L D hf hv
  have he : ∀ i ∈ Tree.nodes v, f i = g i ∧ g i ∈ allowed J z w := by
    refine Tree.branch_induction hf.one F.ratio_ge fun i hi ih => ?_
    obtain ⟨j,hj⟩ := Tree.mem_nodes.mp hi
    have hu : Available F z w i := hj ▸ hh j
    have hp : Tree.product F.protect F.ratio.val (Tree.nodes v) f (some i) =
        Tree.product F.protect F.ratio.val (Tree.nodes v) g (some i) :=
      prod_congr rfl (fun _ hk => (ih _ hk).1)
    rw [h₁ i hi,h₂ i hi,hp]
    exact h.rule b D hu (allow_prod fun _ hk => (ih _ hk).2)
  rw [he₁,he₂,Tree.product_congr (fun i hi => (he i hi).1)]
  exact h.apply (allow_prod fun _ hi => (he _ (Tree.mem_children.mp hi).1).2)

theorem Compatible.estimate (h : Compatible L M z w) (hf : Fit F)
    {E : Type} [SeminormedAddCommGroup E] {χ : J →+ E} {C a P δ : ℝ}
    (hh : Mixed.Terminal.Estimate b L D F χ C a P δ (fun _ => True)) :
    Mixed.Terminal.Estimate b M D F χ C a P δ (Available F z w) := by
  intro v hv ht hu
  rw [h.scalar b D hf hv hu]
  exact hh v hv ht (fun _ => trivial)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
