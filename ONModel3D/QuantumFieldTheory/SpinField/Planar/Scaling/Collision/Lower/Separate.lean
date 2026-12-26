module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Separate.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Mass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample

/-! After reflection each side contains all the original windows once,
so the two mass factors agree. Their common bound and the opposite-sign
separation suffice to remove a cluster with vanishing collision weight.
The exterior windows need no limiting centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le mesh_limit Pos one spot table)
open Collision.Ring (Wall)
open NonGaussian.Harmonic.Spatial (point unit_zero)
open Replica.Free (Dose mirrorDose)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ δ M : ℝ}

private theorem mass_product {P : List Dose} (hp : Pos P) (hm : ∀ u ∈ P, mass u ≤ M) :
    0 ≤ (P.map mass).prod ∧ (P.map mass).prod ≤ |M| ^ P.length := by
  induction P with
  | nil => simp
  | cons u P ih =>
    obtain ⟨h₀, h₁⟩ := ih hp.tail (fun v hv => hm v (List.mem_cons_of_mem _ hv))
    have hu := mass_nonneg (hp u List.mem_cons_self)
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact ⟨mul_nonneg hu h₀, mul_le_mul ((hm u List.mem_cons_self).trans (le_abs_self M))
      h₁ h₀ (abs_nonneg M)⟩

private theorem mirror_product (P N : List Dose) (i : Fin 3) (k : ℤ) :
    ((P.map (mirrorDose i k) ++ N).map mass).prod = ((P ++ N).map mass).prod := by
  simp only [List.map_append, List.map_map, Function.comp_def, mass_mirror]

private theorem separated_square_of_mass (hδ : 0 < δ) (w : Wall) (M : ℝ) (l : ℕ)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ᶠ n : ℕ in atTop, ∀ P N : List Dose, Pos P → Pos N →
      (∀ u ∈ P, ∀ v ∈ N, ∀ i ∈ u.support, ∀ j ∈ v.support,
        δ ≤ dist (point n i) (point n j)) →
      |(table ν z n P N).re| ≤ (P.length.factorial : ℝ) * C^P.length *
        (P.map mass).prod * (N.map mass).prod) :
    ∀ᶠ n : ℕ in atTop, ∀ P N : List Dose, P.length + N.length = l → Pos P → Pos N →
      (∀ u ∈ P ++ N, mass u ≤ M ∧ ∀ i ∈ u.support, δ ≤ w.gap (point n i)) →
      (∀ u ∈ P, ∀ v ∈ N, ∀ i ∈ u.support, ∀ j ∈ v.support,
        δ ≤ dist (point n i) (point n j)) →
      |one ν z n w.axis (w.height n) P N P N| ≤
        (l.factorial : ℝ) * C^l * |M|^l * |M|^l := by
  filter_upwards [hbound, (unit_zero tendsto_id).eventually_le_const hδ]
    with n hb ht P N hl hp hn hm hs
  have he := reflected_distance (w := w) ht (fun u hu => (hm u hu).2) hs
  have hu := hb _ _ ((reflected_pos _ _ hn).append hp) ((reflected_pos _ _ hp).append hn) he
  have hm' := mass_product (hp.append hn) (fun u hu => (hm u hu).1)
  rw [List.length_append, hl] at hm'
  have hprod : ((N ++ P).map mass).prod = ((P ++ N).map mass).prod :=
    (List.perm_append_comm.map mass).prod_eq
  rw [List.length_append, List.length_map, Nat.add_comm, hl, mirror_product, mirror_product,
    hprod] at hu
  exact hu.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm'.2 (by positivity))
    hm'.2 hm'.1 (by positivity))

theorem separated_square_on (h : SeparatedBound ν z) (hδ : 0 < δ) (w : Wall) (M : ℝ) (l : ℕ) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ P N : List Dose, P.length + N.length = l → Pos P → Pos N →
      (∀ u ∈ P ++ N, mass u ≤ M ∧ ∀ i ∈ u.support, δ ≤ w.gap (point n i)) →
      (∀ u ∈ P, ∀ v ∈ N, ∀ i ∈ u.support, ∀ j ∈ v.support,
        δ ≤ dist (point n i) (point n j)) →
      |one ν z n w.axis (w.height n) P N P N| ≤ B := by
  obtain ⟨C,hC,hbound⟩ := mass_bound_on h hδ
  exact ⟨_,separated_square_of_mass hδ w M l hC hbound⟩

theorem separated_square (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hδ : 0 < δ) (w : Wall) (M : ℝ) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ P N : List Dose, P.length + N.length = l → Pos P → Pos N →
      (∀ u ∈ P ++ N, mass u ≤ M ∧ ∀ i ∈ u.support, δ ≤ w.gap (point n i)) →
      (∀ u ∈ P, ∀ v ∈ N, ∀ i ∈ u.support, ∀ j ∈ v.support,
        δ ≤ dist (point n i) (point n j)) →
      |one ν z n w.axis (w.height n) P N P N| ≤
        (l.factorial : ℝ) * (8 * Ring.factor Δ δ)^l * |M|^l * |M|^l :=
  separated_square_of_mass hδ w M l (mul_pos (by norm_num) (Ring.factor_pos Δ hδ))
    (mass_bound h hg hδ)

theorem cap_of_separated {S : LatticeFamily} {μ : FieldLaw 2} {b : ℕ → ℝ} {k : ℕ}
    (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ)) (hc : CollisionLaw μ Δ b)
    (hz : b k = 0) {d δ M : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    {P N : Stage → List Dose} {l : ℕ}
    (hb : ∀ᶠ a in (cluster : Filter Stage), (P a).length + (N a).length = l ∧
      Pos (P a) ∧ Pos (N a) ∧
      (∀ u ∈ P a ++ N a, mass u ≤ M ∧ ∀ i ∈ u.support, d + δ ≤ point a.2 i 0) ∧
      (∀ u ∈ P a, ∀ v ∈ N a, ∀ i ∈ u.support, ∀ j ∈ v.support,
        δ ≤ dist (point a.2 i) (point a.2 j))) :
    Tendsto (fun a : Stage => (table ν z a.2 (List.replicate k (spot 0 a) ++ P a) (N a)).re)
      (cluster : Filter Stage) (𝓝 0) := by
  have hw : (wall d).gap 0 < 0 := sub_neg.mpr hd
  have hi (n : ℕ) (i : Site) (h : d + δ ≤ point n i 0) : δ ≤ (wall d).gap (point n i) :=
    le_sub_iff_add_le'.mpr h
  have hp := ((Cloud.smooth_spot 0).replicate k).mono cluster_le
  have ht := hp.one_collision hp cluster_le h hg hc (Cloud.ne_mirror_of_neg hw)
  rw [hz, zero_mul] at ht
  refine Cloud.tendsto_zero_of_cauchy
    (u := fun a : Stage => one ν z a.2 (wall d).axis ((wall d).height a.2)
      (P a) (N a) (P a) (N a)) ht ?_ ?_
  · refine ⟨(l.factorial : ℝ) * (8 * Ring.factor Δ δ)^l * |M|^l * |M|^l, ?_⟩
    filter_upwards [hb, (mesh_limit.mono_left cluster_le).eventually
      (separated_square h.toRegular hg hδ (wall d) M l)] with a ha hs
    obtain ⟨hl, hP, hN, hm, he⟩ := ha
    exact hs _ _ hl hP hN (fun u hu => ⟨(hm u hu).1, fun i hj => hi _ i ((hm u hu).2 i hj)⟩) he
  have h₀ : ∀ u ∈ List.replicate k (0 : Point 2), (wall d).gap u < 0 := by
    intro u hu
    rwa [List.eq_of_mem_replicate hu]
  filter_upwards [hb, hp.other cluster_le h₀,
    (unit_zero (mesh_limit.mono_left cluster_le)).eventually_le_const hδ] with a ha ho he
  have hw' : ∀ u ∈ P a ++ N a, ∀ i ∈ u.support, δ ≤ (wall d).gap (point a.2 i) :=
    fun u hu i hj => hi _ _ ((ha.2.2.2.1 u hu).2 _ hj)
  obtain ⟨hP, hN⟩ := List.forall_mem_append.mp hw'
  exact Cloud.single_cauchy h.free z a.2 ho Cloud.InSet.nil
    (exterior_side he hP) (exterior_side he hN)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
