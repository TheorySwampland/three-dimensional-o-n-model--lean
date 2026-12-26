module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Symmetry

/-! For disjoint ranges of the two signs, every entry of the same
table converges along the chosen filter. This retains stability and the
pairing estimates even with repeated locations of one sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {P Q N M : List (Point 2)}

theorem joint_result {I : Type} (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (p n : I → Point 2) (hd : ∀ i j, p i ≠ n j) :
    Stable.Result (fun P N => (joint ν z (P.map p) (N.map n) : ℂ)) := by
  let A (a : Stage) : Stable.Data I := fun P N => table ν z a.2
    (P.map fun i => spot (p i) a) (N.map fun i => spot (n i) a)
  have ha (a : Stage) : Stable.Result (A a) :=
    table_result h.free z a.2 (fun i => spot (p i) a) (fun i => spot (n i) a)
      (fun _ => (cube_prob ..).1) (fun _ => (cube_prob ..).1)
  refine Stable.Result.of_tendsto (L := (cluster : Filter Stage)) (A := A)
    (Eventually.of_forall ha) fun P N => ?_
  have he : (P.map p).Disjoint (N.map n) := by
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hy
    exact hd i j hj.symm
  have ht := ((packet_points (P.map p)).mono cluster_le).tendsto_table
    ((packet_points (N.map n)).mono cluster_le) h hg he
  refine ht.congr fun a => ?_
  simp only [A, points, List.map_map, Function.comp_def]

theorem joint_perm (ν : State) (z : UnitFn) (hp : P.Perm Q) (hn : N.Perm M) :
    joint ν z P N = joint ν z Q M := by
  have he : value ν z (points P) (points N) = value ν z (points Q) (points M) := by
    funext a
    have hp' : (points P a).Perm (points Q a) := hp.map _
    have hn' : (points N a).Perm (points M a) := hn.map _
    unfold value table Stable.scaled
    rw [lattice_perm ν hp' hn', (hp'.map _).prod_eq, (hn'.map _).prod_eq]
  exact congrArg (limUnder (cluster : Filter Stage)) he

theorem joint_pair (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) {x y : Point 2} (hxy : x ≠ y) :
    joint ν z [x] [y] = powerKernel Δ x y := by
  rw [joint_of_nodup h hg (by simp [hxy]), Spot.list_pair h hu hxy]

/-- Complete the two finite lists to maps on a common label type.
Two unused points ensure disjoint images even for empty lists. -/
theorem joint_result_on (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : P.Disjoint N) : ∃ A : Stable.Data (Point 2), Stable.Result A ∧
      ∀ p n, p ⊆ P → n ⊆ N → (A p n).re = joint ν z p n := by
  classical
  obtain ⟨b, hb⟩ := P.finite_toSet.exists_notMem
  obtain ⟨a, ha⟩ := (b :: N).finite_toSet.exists_notMem
  change b ∉ P at hb
  change a ∉ b :: N at ha
  let f (i : Point 2) := if i ∈ P then i else a
  let g (j : Point 2) := if j ∈ N then j else b
  have he (i j : Point 2) : f i ≠ g j := by
    unfold f g
    split <;> split
    · next hi hj => rintro rfl; exact hd hi hj
    · next hi _ => rintro rfl; exact hb hi
    · next _ hj => rintro rfl; exact ha (List.mem_cons_of_mem _ hj)
    · exact fun e => ha (List.mem_cons.mpr (.inl e))
  refine ⟨_, joint_result h hg f g he, fun p n hp hn => ?_⟩
  have hp' : p.map f = p :=
    (List.map_congr_left (g := id) fun x hx => ite_eq_left (hp hx)).trans (List.map_id _)
  have hn' : n.map g = n :=
    (List.map_congr_left (g := id) fun x hx => ite_eq_left (hn hx)).trans (List.map_id _)
  rw [hp', hn', Complex.ofReal_re]

theorem joint_nonneg (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : P.Disjoint N) : 0 ≤ joint ν z P N := by
  obtain ⟨A, ha, he⟩ := joint_result_on h hg hd
  exact (ha.nonneg P N).trans_eq (he P N (List.Subset.refl P) (List.Subset.refl N))

theorem joint_unbalanced (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : P.Disjoint N) (hne : P.length ≠ N.length) : joint ν z P N = 0 := by
  obtain ⟨A, ha, he⟩ := joint_result_on h hg hd
  rw [← he P N (List.Subset.refl P) (List.Subset.refl N), ha.symmetric.neutral P N hne,
    Complex.zero_re]

theorem joint_vacuum (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) :
    joint ν z [] [] = 1 := by
  obtain ⟨A, ha, he⟩ := joint_result_on h hg (P := []) (N := []) (by simp)
  rw [← he [] [] (List.Subset.refl _) (List.Subset.refl _), ha.vacuum, Complex.one_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
