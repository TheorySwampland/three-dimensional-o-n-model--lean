module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Action
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Local
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Conditional
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Two comparisons in the strength of an axial field for three and four
components. The relative partition function of imaginary rotations in a plane
through the axis increases with every field strength. The two-point function
of a coordinate orthogonal to the axis decreases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open QuantumFieldTheory.SpinField.OrderedPhase.Radial
open QuantumFieldTheory.SpinField.Critical.AxialComparison

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j k : Fin N} {A : Finset (Fin N)}
  {u v : E → I} {J : E → ℝ} {h h' : I → ℝ}


omit [Fintype I] in
/-- The weight of an imaginary rotation in the plane of the first block. -/
theorem bend_coord {D : Split A i k} (hD : IsPlanar D j) (t : E → ℝ) (σ : I → Spin N) :
    bend u v J t (fun x => (D.coord (σ x)).1) =
      (Complex.exp (FixedCenter.Large.twist u v J i j t σ)).re := by
  simp only [bend, hD.2, QuantumFieldTheory.SpinField.OrderedPhase.Radial.pair, cross,
    FixedCenter.Large.twist, FixedCenter.Large.contact, FixedCenter.Large.wedge]

theorem covariance_bend_nonneg {D : Split A i k} (hD : IsPlanar D j) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (t : E → ℝ) (x : I) :
    0 ≤ covariance (act i u v J h) (fun σ => (Complex.exp (FixedCenter.Large.twist u v J i j t σ)).re)
      (fun σ => (σ x).val i) := by
  let S := graph u v hJ hh
  let F (z : I → Coords) := bend u v J t (fun x => (z x).1)
  have hF : Continuous F := (continuous_bend u v J t).comp
    (continuous_pi fun x => continuous_fst.comp (continuous_apply x))
  have hs (w : I → unitInterval) (a : I → D.P.Ω) (b : I → D.Q.Ω) :
      F (sample D.P D.Q w a b) = bend u v (bondStrength u v J w) t (D.P.dir ∘ a) :=
    bend_radius u v J t w (D.P.dir ∘ a)
  have hc (w : I → unitInterval) : S.conditional D.P D.Q F w = average D.P.μ D.P.dir u v J h
      (fun a => bend u v (bondStrength u v J w) t (D.P.dir ∘ a)) w :=
    S.conditional_first D.P D.Q w (hs w)
  have hp := (density_act (h := h) D hJ hh).positive hF (continuous_spin x)
    (by
      intro w w' hw
      rw [hc, hc]
      exact hD.1.mono u v hJ hh t hw)
    (S.monotone_spin _ _ x) (fun w => by
      have h1 (a : I → D.P.Ω) (b : I → D.Q.Ω) : (F * spin x) (sample D.P D.Q w a b) =
          radius w x * (bend u v (bondStrength u v J w) t (D.P.dir ∘ a) * face D.P.dir x a) := by
        rw [Pi.mul_apply, hs, spin_sample]
        ring
      change S.conditional D.P D.Q F w * _ ≤ S.conditional D.P D.Q (F * spin x) w
      rw [hc, S.conditional_spin, S.conditional_first D.P D.Q w h1, Graph.average_scale]
      have h2 := mul_le_mul_of_nonneg_left (hD.1.assoc u v hJ hh t x w) (radius_nonneg w x)
      refine le_trans (le_of_eq ?_) h2
      exact mul_left_comm _ _ _)
  have he := covariance_nonneg (continuous_act i u v J h) hp
  have h3 (σ : I → Spin N) : F (D.coord ∘ σ) =
      (Complex.exp (FixedCenter.Large.twist u v J i j t σ)).re := bend_coord hD t σ
  have h4 (σ : I → Spin N) : spin x (D.coord ∘ σ) = (σ x).val i := D.fst _
  simpa only [h3, h4] using he

omit [Fintype I] in
theorem continuous_twist_re (t : E → ℝ) : Continuous fun σ : I → Spin N =>
    (Complex.exp (FixedCenter.Large.twist u v J i j t σ)).re :=
  Complex.continuous_re.comp (FixedCenter.Large.Plane.continuous_twist t).cexp

/-- The relative weight of an imaginary rotation increases with the field. -/
theorem mean_twist_mono (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hle : ∀ x, h x ≤ h' x) (t : E → ℝ) :
    mean (act i u v J h) (fun σ => (Complex.exp (FixedCenter.Large.twist u v J i j t σ)).re) ≤
      mean (act i u v J h') (fun σ => (Complex.exp (FixedCenter.Large.twist u v J i j t σ)).re) := by
  obtain ⟨A, k, D, hD⟩ := exists_planar h3 h4 hij
  exact mean_mono (continuous_twist_re t) (fun w hw x => covariance_bend_nonneg hD hJ hw t x) hh hle

/-- The two-point function of the second block is negatively correlated with the axis. -/
theorem covariance_right_nonneg (D : Split A i j) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (x y z : I) : 0 ≤ covariance (act i u v J h) (fun σ => -proj Aᶜ (σ x) (σ y))
      (fun σ => (σ z).val i) := by
  let S := graph u v hJ hh
  have hc : Continuous fun s : I → Coords => -right x y s := (continuous_right x y).neg
  have hw : Word D.Q.dir (edge D.Q.dir x y) := .edge x y
  have hg := D.Q.good u v (J := J) (h := (0 : I → ℝ)) hJ le_rfl
  have hp := (density_act (h := h) D hJ hh).positive_right (r := fun _ => 0)
    (t := fun w => -(radius (otherBlock w) x * radius (otherBlock w) y)) hc hw
    (fun w a b => by rw [zero_add, right_sample, neg_mul]) (fun w w' hw' => by
      simp only [zero_add, neg_mul]
      exact neg_le_neg (monotone_word x y (hg.mono hw) (hg.mem hw) (antitone_otherBlock hw'))) z
  have h1 (σ : I → Spin N) : right x y (D.coord ∘ σ) = proj Aᶜ (σ x) (σ y) := D.right _ _
  simp only [h1] at hp
  exact covariance_nonneg (continuous_act i u v J h) hp

/-- Exchanging two coordinates different from the axis keeps the means. -/
theorem mean_relabel (π : Equiv.Perm (Fin N)) (hπ : π i = i) (F : (I → Spin N) → ℝ) :
    mean (act i u v J h) (fun σ => F fun x => relabel π (σ x)) = mean (act i u v J h) F := by
  let T : (I → Spin N) ≃ₜ (I → Spin N) := Homeomorph.piCongrRight fun _ => relabel π
  have hT : MeasurePreserving T (prior I N) (prior I N) :=
    measurePreserving_pi (fun _ : I => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun _ => relabel π) fun _ => relabel_preserving π
  have he (σ : I → Spin N) : act i u v J h (T σ) = act i u v J h σ := by
    have h1 (x : I) : (T σ x).val i = (σ x).val i := by
      change (relabel π (σ x)).val i = _
      rw [relabel_apply, hπ]
    have h2 (x y : I) : inner ℝ (T σ x).val (T σ y).val = inner ℝ (σ x).val (σ y).val :=
      LinearIsometryEquiv.inner_map_map _ _ _
    simp only [act, LayerBridge.Capacity.exchange, projection, h1, h2]
  rw [mean, mean]
  refine congrArg (· / _) (Eq.trans ?_ (hT.integral_comp T.measurableEmbedding _))
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change F (T σ) * _ = F (T σ) * Real.exp (act i u v J h (T σ))
  rw [he]

/-- The two-point function of a transverse coordinate decreases with the field. -/
theorem mean_pair_anti (h2 : 2 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hle : ∀ x, h x ≤ h' x) (x y : I) :
    mean (act i u v J h') (fun σ => (σ x).val j * (σ y).val j) ≤
      mean (act i u v J h) (fun σ => (σ x).val j * (σ y).val j) := by
  obtain ⟨A, hi, hj, ⟨D⟩⟩ := exists_separating h2 h4 hij
  have hx (x : I) (c : Fin N) : Continuous fun σ : I → Spin N => (σ x).val c :=
    (EuclideanSpace.proj c).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  have hc : Continuous fun σ : I → Spin N => proj Aᶜ (σ x) (σ y) :=
    continuous_finsetSum _ fun c _ => (hx x c).mul (hx y c)
  have hy (c : Fin N) : Continuous fun σ : I → Spin N => (σ x).val c * (σ y).val c :=
    (hx x c).mul (hx y c)
  have hm : mean (act i u v J h) (fun σ => -proj Aᶜ (σ x) (σ y)) ≤
      mean (act i u v J h') (fun σ => -proj Aᶜ (σ x) (σ y)) :=
    mean_mono hc.neg (fun w hw z => covariance_right_nonneg D hJ hw x y z) hh hle
  have he (w : I → ℝ) : mean (act i u v J w) (fun σ => -proj Aᶜ (σ x) (σ y)) =
      -(Aᶜ.card * mean (act i u v J w) (fun σ => (σ x).val j * (σ y).val j)) := by
    have h0 := continuous_act i u v J w (N := N)
    have h5 (c : Fin N) (hc : c ∈ Aᶜ) : mean (act i u v J w) (fun σ => (σ x).val c * (σ y).val c) =
        mean (act i u v J w) (fun σ => (σ x).val j * (σ y).val j) := by
      have hci : c ≠ i := fun he => Finset.mem_compl.mp hc (he ▸ hi)
      rw [← mean_relabel (Equiv.swap j c) (Equiv.swap_apply_of_ne_of_ne hij hci.symm)
        (fun σ => (σ x).val j * (σ y).val j)]
      simp only [relabel_apply, Equiv.swap_apply_left]
    have h6 : ∀ S ⊆ Aᶜ, mean (act i u v J w) (fun σ => ∑ c ∈ S, (σ x).val c * (σ y).val c) =
        S.card * mean (act i u v J w) (fun σ => (σ x).val j * (σ y).val j) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [LayerBridge.Capacity.mean_const h0]
      | insert c S hcS ih =>
        intro hS
        simp only [Finset.sum_insert hcS]
        rw [LayerBridge.Capacity.mean_add _ (hy c) (continuous_finsetSum _ fun c _ => hy c) h0,
          ih ((Finset.subset_insert _ _).trans hS), h5 c (hS (Finset.mem_insert_self _ _)),
          Finset.card_insert_of_notMem hcS]
        push_cast
        ring
    rw [LayerBridge.Capacity.mean_neg]
    exact congrArg _ (h6 _ (Finset.Subset.refl _))
  rw [he, he, neg_le_neg_iff] at hm
  have hp : (0 : ℝ) < Aᶜ.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, Finset.mem_compl.mpr hj⟩)
  exact le_of_mul_le_mul_left hm hp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
