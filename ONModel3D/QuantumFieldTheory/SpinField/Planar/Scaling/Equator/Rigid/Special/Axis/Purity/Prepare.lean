module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The plane forecast of a priced reading converges to a vector of the
physical vacuum space. The box, the distance and the reading may vary with
the mesh. Part of the distance is kept as a heat time of a fixed physical
length, which removes the high energies of the bounded local preparation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity

open Filter MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed
open Stiffness.Markov (reindex)
open Recovery.Plane (face)
open Equator.Loop.Time.Light
open Equator.Plane (layer block block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Selection.Network.Eliminate.Origin.Outside
open scoped Topology Real Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} {U : Ultrafilter ℕ} {t : ℕ → ℝ} {r p h : ℕ → ℕ}
    {X : ℕ → Observable} {Q R u : ℝ}

/-- A bounded sequence of plane vectors of the readings. -/
theorem exists_section {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ᶠ i in U, ∃ hX : IsBoundedObservable (X i),
      ‖V ν (p i) (X i) hX‖ ≤ C ∧ DependsOn (X i) (box (p i) : Set Site)) :
    ∃ x : Ultra.sections (Plane.family ν),
      ∀ᶠ i in U, ∃ hX : IsBoundedObservable (X i),
        DependsOn (X i) (box (p i) : Set Site) ∧ x.val i = V ν (p i) (X i) hX := by
  classical
  let P (i : ℕ) := ∃ hX : IsBoundedObservable (X i),
    ‖V ν (p i) (X i) hX‖ ≤ C ∧ DependsOn (X i) (box (p i) : Set Site)
  let f (i : ℕ) := if h : P i then V ν (p i) (X i) h.choose else 0
  have hf (i) : ‖f i‖ ≤ C := by
    by_cases h : P i
    · rw [show f i = V ν (p i) (X i) h.choose from dite_eq_left h]
      exact h.choose_spec.1
    · rw [show f i = 0 from dite_eq_right h,norm_zero]
      exact hC
  refine ⟨⟨f,C,hf⟩,?_⟩
  exact he.mono fun i h => ⟨h.choose,h.choose_spec.2,dite_eq_left (show P i from h)⟩

set_option maxHeartbeats 850000 in
theorem truncated (hν : IsFreeBoundaryState betaChi ν) (hQ : 0 < Q)
    (hr : Tendsto r U atTop) (hp : Tendsto p U atTop) (hw : ∀ᶠ i in U, 16*r i ≤ p i)
    (hX : ∀ᶠ i in U, Priced (r i) (X i) Q) :
    ∃ (x : Ultra.sections (Plane.family ν)) (B : ℝ), 0 < B ∧
      (∀ᶠ i in U, ∃ hX : IsBoundedObservable (X i),
        DependsOn (X i) (box (p i) : Set Site) ∧ x.val i = V ν (p i) (X i) hX) ∧
      ∀ ε > (0 : ℝ), ∃ K L : ℕ, ∀ᶠ i in U,
        Truncated ν (x.val i) (twin (p i) (X i)) (L*(K*p i)) B ε := by
  obtain ⟨C,hC,hinputs⟩ := inputs hν hQ
  obtain ⟨_,_,hbase⟩ := hinputs 1 one_pos
  have he : ∀ᶠ i in U, ∃ hX : IsBoundedObservable (X i),
      ‖V ν (p i) (X i) hX‖ ≤ √C ∧ DependsOn (X i) (box (p i) : Set Site) := by
    filter_upwards [hr.eventually hbase,hw,hX] with i hi hwi hxi
    exact ⟨hxi.bounded,((hi (p i) hwi (X i) hxi).2.2 hxi.bounded).1,
      dependsOn_box_mono (by omega) hxi.support⟩
  obtain ⟨x,hx⟩ := exists_section (Real.sqrt_nonneg C) he
  refine ⟨x,√(2*C),by positivity,hx,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,herr⟩ := exterior_small C hε
  obtain ⟨K,hK,hprice⟩ := hinputs δ hδ
  obtain ⟨L,_,hshield⟩ := Guard.screened ν hν hC.le hδ
  have hkp : Tendsto (fun i => K*p i) U atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by omega : 0 < K)) hp
  refine ⟨K,L,?_⟩
  filter_upwards [hr.eventually hprice,hkp.eventually hshield,hw,hX,hx]
    with i hi hs hwi hgi hxi
  obtain ⟨hD,ht,hv⟩ := hi (p i) hwi (X i) hgi
  obtain ⟨hX,_,hxi⟩ := hxi
  have hA := twin_bounded (p i) hX
  have hA₀ := twin_nonneg (p i) hgi.nonneg
  obtain ⟨_,hu,hden⟩ := hv hX
  rw [hxi]
  refine ⟨hu,hden,?_⟩
  have hm := planar_matrices (M := L*(K*p i)) (r := K*p i) hC.le (hA.integrable ν) hA₀
    (fun H hH => hs _ le_rfl H hH _ hA hD hA₀ ht)
  filter_upwards [hm] with H hH
  obtain ⟨hsub,hH⟩ := hH
  refine ⟨hsub,?_⟩
  filter_upwards [hH] with k hk
  obtain ⟨T,hT,hclose⟩ := hk
  exact ⟨T,hT,hclose.trans herr⟩

/-- A heat time of physical length R fits into the distance between box and plane. -/
theorem split_distance (hR : 0 < R) (hr : Tendsto r U atTop)
    (har : Tendsto (fun i => Real.exp (-(t i)) * (r i : ℝ)) U (𝓝 R)) (hu : 18 < u)
    (hhr : Tendsto (fun i => (h i : ℝ) / (r i : ℝ)) U (𝓝 u)) :
    let p := fun i => h i - 2*Plane.count t R i
    Tendsto p U atTop ∧ (∀ᶠ i in U, 16*r i ≤ p i ∧ h i = p i + 2*Plane.count t R i) ∧
      ∀ K L : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in U, ((L*(K*p i) : ℕ) : ℝ) ≤ D*Real.exp (t i) := by
  intro p
  have hr₁ := hr.eventually_ge_atTop 1
  have hwidth : ∀ᶠ i in U, 16*r i ≤ p i ∧ h i = p i + 2*Plane.count t R i := by
    filter_upwards [har.eventually (eventually_ge_nhds (half_lt_self hR)),
      hhr.eventually (eventually_ge_nhds hu),hr₁] with i hlow hratio hri
    have hrpos : 0 < (r i : ℝ) := Nat.cast_pos.mpr hri
    rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _)] at hlow
    rw [le_div_iff₀ hrpos] at hratio
    have hlarge : 18 * r i ≤ h i := by exact_mod_cast hratio
    have hcount : (Plane.count t R i : ℝ) ≤ Real.exp (t i) / 2 * R :=
      Nat.floor_le (by positivity)
    have hcount' : (Plane.count t R i : ℝ) ≤ r i := by linarith
    have hc : Plane.count t R i ≤ r i := by exact_mod_cast hcount'
    dsimp [p]
    omega
  refine ⟨tendsto_atTop_mono' _ (hwidth.mono fun i hi => le_trans (by omega) hi.1) hr,hwidth,?_⟩
  intro K L
  let D := ((L:ℝ)*K+1) * (u+1) * (2*R)
  have hu' : 0 < u+1 := by linarith
  refine ⟨D,by unfold D; positivity,?_⟩
  filter_upwards [har.eventually_le_const (show R < 2*R by linarith),
    hhr.eventually_le_const (show u < u+1 by linarith),hr₁] with i hspacing hratio hri
  have hrpos : 0 < (r i : ℝ) := Nat.cast_pos.mpr hri
  rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)] at hspacing
  rw [div_le_iff₀ hrpos] at hratio
  have hp : (p i : ℝ) ≤ (h i : ℝ) := Nat.cast_le.mpr (Nat.sub_le ..)
  have hbound : (p i : ℝ) ≤ (u+1)*((2*R)*Real.exp (t i)) :=
    hp.trans (hratio.trans (mul_le_mul_of_nonneg_left hspacing hu'.le))
  push_cast
  calc
    (L:ℝ) * (K * (p i : ℝ)) = ((L:ℝ)*K) * (p i : ℝ) := by ring
    _ ≤ ((L:ℝ)*K+1) * (p i : ℝ) := by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
    _ ≤ ((L:ℝ)*K+1)*((u+1)*((2*R)*Real.exp (t i))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = D*Real.exp (t i) := by unfold D; ring

set_option maxHeartbeats 1000000 in
/-- The plane vectors of priced readings at a fixed physical distance are physical. -/
theorem prepare {W : Ultrafilter (ℕ × ℕ)} (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop) (hQ : 0 < Q)
    (hR : 0 < R) (hr : Tendsto r U atTop)
    (har : Tendsto (fun i => Real.exp (-(t i)) * (r i : ℝ)) U (𝓝 R)) (hu : 18 < u)
    (hhr : Tendsto (fun i => (h i : ℝ) / (r i : ℝ)) U (𝓝 u))
    (hX : ∀ᶠ i in U, Priced (r i) (X i) Q) :
    ∃ v : Ultra.sections (Plane.family ν),
      (∀ᶠ i in U, ∃ hX : IsBoundedObservable (X i), v.val i = V ν (h i) (X i) hX) ∧
      ∃ y, Plane.toWhole hν hW ht y = Ultra.vector U v := by
  let p (i : ℕ) := h i - 2*Plane.count t R i
  obtain ⟨hp,hwide,hscale⟩ := split_distance hR hr har hu hhr
  obtain ⟨x,B,hB,hx,hrow⟩ := truncated hν hQ hr hp (hwide.mono fun _ h => h.1) hX
  have happrox : Approximation U t x := by
    intro ε hε
    obtain ⟨K,L,hrange⟩ := hrow (ε/2) (half_pos hε)
    obtain ⟨D',hD',hbox⟩ := hscale K L
    refine ⟨B,hB,D',hD',?_⟩
    filter_upwards [hrange,hbox] with i hi hbi
    obtain ⟨hpos,hdens,hmat⟩ := hi
    refine ⟨L*(K*p i),hbi,?_⟩
    have hm := transfer hν (x.val i) hpos hdens (layer (L*(K*p i))) hB.le (half_pos hε) hmat i
    rw [add_halves] at hm
    filter_upwards [hm] with n hn
    filter_upwards [hn] with k hk
    obtain ⟨hd,T,hT,herr⟩ := hk
    exact ⟨hd,T,hT,herr⟩
  let A := Plane.wholePower (Plane.step hν) (Plane.step_norm hν) (Plane.count t R)
  refine ⟨Ultra.act A x,?_,?_⟩
  · filter_upwards [hx,hwide] with i hxi hi
    obtain ⟨hX,hD,he⟩ := hxi
    refine ⟨hX,?_⟩
    change (Plane.step hν ^ Plane.count t R i) (x.val i) = _
    have hv := advance hν (p i) (X i) hX hD le_rfl (Plane.count t R i)
    rw [← hi.2] at hv
    rw [he,hv]
  · obtain ⟨y,hy⟩ := heat_of_approx hν hW ht x happrox hR
    exact ⟨y,by rw [← Ultra.operator_vector]; exact hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity
end
