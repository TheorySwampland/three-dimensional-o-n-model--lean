module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Law

/-! Endpoint and edge multiplicity moments of the normalized path law.
The signed and absolute moments differ only by the sign between the
two ways of joining distinct tagged copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

theorem start_hasSum (hf : 0 ≤ f) (x : V) :
    HasSum (fun p => weight A f p * (if (route A p).start = x then 1 else 0))
      (f x * A.m f x / 2) := by
  have h := total_hasSum A (f := f) (r := f x * A.m f x)
    (fun y _ _ => if y = x then 1 else 0)
    (by rw [total_start]; exact (Valued.ofReal (hf x)).mul (read_arm A hf x))
  refine h.congr_fun fun p => ?_
  simp only [route]
  split_ifs with h <;> simp [h]

theorem stop_hasSum (hf : 0 ≤ f) (x : V) :
    HasSum (fun p => weight A f p * (if (route A p).stop = x then 1 else 0))
      (f x * A.m f x / 2) := by
  have h := total_hasSum A (f := f) (r := f x * A.m f x)
    (fun _ y _ => if y = x then 1 else 0)
    (by rw [total_stop]; exact (Valued.ofReal (hf x)).mul (read_arm A hf x))
  refine h.congr_fun fun p => ?_
  simp only [route]
  split_ifs with h <;> simp [h]

theorem legs_hasSum (hf : 0 ≤ f) (x : V) :
    HasSum (fun p => weight A f p * (route A p).legs x) (f x * A.m f x) := by
  simpa only [Route.legs, mul_add, add_halves] using (start_hasSum A hf x).add (stop_hasSum A hf x)

theorem arc_hasSum (hf : 0 ≤ f) (d e : Arc E) :
    HasSum (fun p => weight A f p * ((p.val.2.2.2 d : ℝ) * p.val.2.2.2 e))
      (directCost A f d e / 2) := by
  have h := total_hasSum A (f := f) (r := directCost A f d e)
    (fun _ _ m => (m.2 d : ℝ≥0∞) * m.2 e)
    (by rw [total_cut]; exact read_cut A hf d e)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h

variable (f)

omit [DecidableEq E] in
theorem pair_symm (a b : V) : pair A f a b = pair A f b a := by
  unfold pair
  exact congrArg _ (funext fun _ => by ring_nf)

omit [DecidableEq E] in
theorem separated_reverse (d e : Arc E) :
    separated A f e d = separated A f (rev d) (rev e) := by
  rw [separated, separated, origin_rev, dest_rev, dest_rev, origin_rev,
    mul_comm (A.J e.1)]
  refine congrArg (A.J d.1 * A.J e.1 * ·) ?_
  unfold tag
  exact congrArg _ (funext fun _ => by ring_nf)

/-- The sum of the two products of traversal counts, for equally or
oppositely directed occurrences. -/
def combined (e d : E) (b : Bool) : ℝ :=
  (directCost A f (e,true) (d,b) + directCost A f (e,false) (d,!b)) / 2

theorem combined_same (e d : E) :
    combined A f e d true =
      (if e = d then A.J e * pair A f (A.u e) (A.v e) else 0) +
        (separated A f (e,true) (d,true) + separated A f (e,false) (d,false)) := by
  rw [combined, directCost, directCost, separated_reverse A f (e,true) (d,true),
    separated_reverse A f (e,false) (d,!true)]
  simp only [Bool.not_true, rev, Bool.not_false, Prod.mk.injEq, and_true, origin, dest,
    Stiffness.Spectator.source, Stiffness.Spectator.target, Bool.false_eq_true, ite_false, ite_true]
  rw [pair_symm A f (A.v e)]
  ring_nf

theorem combined_opposite (e d : E) :
    combined A f e d false =
      separated A f (e,true) (d,false) + separated A f (e,false) (d,true) := by
  rw [combined, directCost, directCost, separated_reverse A f (e,true) (d,false),
    separated_reverse A f (e,false) (d,!false)]
  simp [rev]
  ring_nf

theorem combined_add (e d : E) :
    combined A f e d true + combined A f e d false = edgeCost A f e d := by
  rw [combined_same, combined_opposite, edgeCost]
  simp only [Fintype.sum_bool]
  ring_nf

variable {f}

theorem combined_hasSum (hf : 0 ≤ f) (e d : E) (b : Bool) :
    HasSum (fun p => weight A f p * ((p.val.2.2.2 (e,true) : ℝ) * p.val.2.2.2 (d,b) +
      (p.val.2.2.2 (e,false) : ℝ) * p.val.2.2.2 (d,!b))) (combined A f e d b) := by
  simp only [combined, add_div, mul_add]
  exact (arc_hasSum A hf _ _).add (arc_hasSum A hf _ _)

theorem count_hasSum (hf : 0 ≤ f) (e d : E) :
    HasSum (fun p => weight A f p * ((route A p).count e * (route A p).count d))
      (edgeCost A f e d) := by
  rw [← combined_add]
  refine ((combined_hasSum A hf e d true).add
    (combined_hasSum A hf e d false)).congr_fun fun p => ?_
  simp only [route, unsigned, Bool.not_true, Bool.not_false]
  ring_nf

theorem flow_hasSum (hf : 0 ≤ f) (e d : E) :
    HasSum (fun p => weight A f p * ((route A p).flow e * (route A p).flow d))
      (combined A f e d true - combined A f e d false) := by
  refine ((combined_hasSum A hf e d true).sub
    (combined_hasSum A hf e d false)).congr_fun fun p => ?_
  simp only [route, signed, Bool.not_true, Bool.not_false]
  ring_nf

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
