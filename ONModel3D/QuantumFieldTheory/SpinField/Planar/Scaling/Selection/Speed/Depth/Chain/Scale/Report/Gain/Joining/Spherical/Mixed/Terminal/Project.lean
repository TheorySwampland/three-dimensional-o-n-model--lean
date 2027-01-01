module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Printed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Finish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Commutation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one finite upper bound for all printed coefficients, row
lengths and matrix entries. The bound does not involve the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    [Algebra ℝ J] [Fintype κ]
    {χ : J →+ E} {b : Book κ} {v : Family}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {C H M a : ℝ} {U : Item → Prop} {m : Leg → J}

structure Desk (b : Book κ) (D : Module.End J (κ → J)) (χ : J →+ E) (C M : ℝ) : Prop where
  large : 1 ≤ M
  rows : Fintype.card κ ≤ M
  entry : ∀ i j, ‖χ (Book.entry D i j)‖ ≤ M
  left : ∀ i, (Fintype.card ↥(b.inner i).support:ℝ) ≤ M
  right : ∀ i, (Fintype.card ↥(b.outer i).support:ℝ) ≤ M
  front : ∀ i (k : (b.inner i).support),
    ‖χ (algebraMap ℝ J (headCoeff b i k))‖ * C^(Pattern.direct k.val).size ≤ M
  rear : ∀ i (k : (b.outer i).support),
    ‖χ (algebraMap ℝ J (footCoeff b i k))‖ * C^(Pattern.inverted k.val).size ≤ M

theorem Desk.pos (h : Desk b D χ C M) : 0 < M := zero_lt_one.trans_le h.large

omit [Algebra ℝ J] [Fintype κ] in
theorem upper {ι : Type} [Finite ι] (f : ι → ℝ) : ∃ M, ∀ i, f i ≤ M := by
  obtain ⟨M,hM⟩ := (Set.finite_range f).bddAbove
  exact ⟨M,fun i => hM (Set.mem_range_self i)⟩

theorem desk (b : Book κ) (D : Module.End J (κ → J)) (χ : J →+ E) (C : ℝ) :
    ∃ M, Desk b D χ C M := by
  obtain ⟨x,hx⟩ := upper fun i : κ × κ => ‖χ (Book.entry D i.1 i.2)‖
  obtain ⟨y,hy⟩ := upper fun i : κ => (Fintype.card ↥(b.inner i).support:ℝ)
  obtain ⟨z,hz⟩ := upper fun i : κ => (Fintype.card ↥(b.outer i).support:ℝ)
  obtain ⟨a,ha⟩ := upper fun s : Σ i, ↥(b.inner i).support =>
    ‖χ (algebraMap ℝ J (headCoeff b s.1 s.2))‖ * C^(Pattern.direct s.2.val).size
  obtain ⟨d,hd⟩ := upper fun s : Σ i, ↥(b.outer i).support =>
    ‖χ (algebraMap ℝ J (footCoeff b s.1 s.2))‖ * C^(Pattern.inverted s.2.val).size
  refine ⟨max 1 (max (Fintype.card κ:ℝ) (max x (max y (max z (max a d))))),
    le_max_left _ _,?_,fun i j => (hx (i,j)).trans ?_,fun i => (hy i).trans ?_,
    fun i => (hz i).trans ?_,fun i k => (ha ⟨i,k⟩).trans ?_,fun i k => (hd ⟨i,k⟩).trans ?_⟩
  all_goals simp only [le_max_iff,le_refl,or_true,true_or]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Read the two columns of the actual printed book. The bound
applies to transformed and untransformed endpoints alike. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    [Algebra ℝ J] [Fintype κ]
    {χ : J →+ E} {b : Book κ} {v : Family}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {C H M a : ℝ} {U : Item → Prop} {m : Leg → J}

variable [NormedSpace ℝ E]
    (h : Fit F) (e : F.ends = b.ends) (hc : Rate χ C a) (hH : 1 ≤ H)
    (hm : Changes L (snap F 16) m) (hh : ∀ x, ‖χ (m x)‖ ≤ H)
    (hd : Desk b D χ (H*C) M) (hk : Width F b.unit K)
    (he : Edge z w q) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
include h e hc hH hm hh hd hk he hz hw

theorem front (k : κ) :
    Pays b L D F χ C a (Fore F K (move z w q)) (M^2)
      (lift J z w (b.front J q k)) := by
  rw [lifted_front]
  have hn := hd.pos
  refine (Pays.sum h hc hn.le (r := M) ?_).mono ?_ (fun _ => id)
  · intro i _
    obtain ⟨ht,hp⟩ := fitted_inner h e k i
    exact (((hm.paint he hz hw hp.short h ht.1 hc hH hh
      (fore he hz hw h ht hk hp)).smul hc _).mono (hd.front k i) (fun _ => id)).pays
  rw [card_univ,pow_two]
  exact mul_le_mul_of_nonneg_right (hd.left k) hn.le

theorem rear (k : κ) :
    Pays b L D F χ C a (Aft F K (move z w q)) (M^2)
      (lift J z w (b.rear J q k)) := by
  rw [lifted_rear]
  have hn := hd.pos
  refine (Pays.sum h hc hn.le (r := M) ?_).mono ?_ (fun _ => id)
  · intro i _
    obtain ⟨ht,hp⟩ := fitted_outer h e k i
    exact (((hm.paint he hz hw hp.short h ht.1 hc hH hh
      (aft he hz hw h ht hk hp)).smul hc _).mono (hd.rear k i) (fun _ => id)).pays
  rw [card_univ,pow_two]
  exact mul_le_mul_of_nonneg_right (hd.right k) hn.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! A bounded scalar matrix contracts the rear readings with the
front words. Move the outer linear packet before paying each word. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    [Algebra ℝ J] [Fintype κ]
    {χ : J →+ E} {b : Book κ} {v : Family}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {C H M a : ℝ} {U : Item → Prop} {m : Leg → J}

omit [Fintype κ] [Algebra ℝ J] in
theorem diagonal (z : Atlas.Space) (y : Space J) : lift J z z y = y := by
  refine Mark.token_ext (U := lift J z z) (V := AlgHom.id J _) ?_ y
  intro x
  rw [lift_token,leg,change_self,scale_self]
  rfl

theorem move_diagonal (z : Atlas.Space) (q : Sphere) : move z z q = q := by
  rw [move,change_self,scale_self]

theorem Pays.smul {x : Space J} (hx : Pays b L D F χ C a U r x)
    (hc : Rate χ C a) (d : J) :
    Pays b L D F χ C a U (‖χ d‖ * r) (d • x) :=
  hx.along (d • LinearMap.id) (fun _ hy => hy.smul hc d)

theorem Desk.row (hd : Desk b D χ H M) (hc : Rate χ C a)
    (i : κ) (g : κ → J) (hr : 0 ≤ r) (hg : ∀ j, ‖χ (g j)‖ ≤ r) :
    ‖χ (∑ j, Book.entry D i j * g j)‖ ≤ M^2*r := by
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => (hc.mul _ _).trans
    (mul_le_mul (hd.entry i j) (hg j) (norm_nonneg _) hd.pos.le)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_right hd.rows (mul_nonneg hd.pos.le hr)

variable [NormedSpace ℝ E]

theorem Desk.project (hd : Desk b D χ H M) (h : Fit F) (hc : Rate χ C a)
    {s : ℝ} {f g : κ → Space J} {x : Space J} (P : Module.End J (Space J))
    (T : Space J →ₗ[J] J)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hf : ∀ i, Pays b L D F χ C a U s (P (f i)))
    (hg : ∀ j, ‖χ (T (g j * x))‖ ≤ r) :
    Pays b L D F χ C a U (M^3*r*s) (P (strips T D f g x)) := by
  have hn := hd.pos
  rw [strips,map_sum]
  simp only [map_smul]
  refine (Pays.sum h hc (r := M^2*r*s) (by positivity) ?_).mono ?_ (fun _ => id)
  · intro i _
    exact ((hf i).smul hc _).mono
      (mul_le_mul_of_nonneg_right (hd.row hc i _ hr hg) hs) (fun _ => id)
  rw [card_univ]
  exact (mul_le_mul_of_nonneg_right hd.rows (by positivity : 0 ≤ M^2*r*s)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
