module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.PeriodData
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Algebra

/-! The outer template and its unit move together. One extra level at the
next visit exactly preserves the lattice coordinates and the volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Network Critical WordJet PowerSeries
open scoped Classical

variable {κ : Type} (F : Flow.Frame κ)

def mesh (i j : ℕ) : Spacing :=
  ⟨F.period ^ i / F.period ^ j,div_pos (pow_pos F.period_pos _) (pow_pos F.period_pos _)⟩

def marks (i j : ℕ) (k : Fin F.ends.count) : List Signal.Mark :=
  let p := F.ends.outer k
  List.ofFn fun n : Fin p.size =>
    (Collision.cell (mesh F i j) (p.point n),⌊F.ends.unit.val / (mesh F i j).val⌋₊,p.color n)

def volume (i j : ℕ) : ℝ := ((mesh F i j).val⁻¹)^3

theorem mesh_next (i j : ℕ) : mesh F (i+1) (j+1) = mesh F i j := by
  apply Subtype.ext
  change F.period ^ (i+1) / F.period ^ (j+1) = F.period ^ i / F.period ^ j
  rw [pow_succ,pow_succ,mul_div_mul_right _ _ F.period_pos.ne']

theorem marks_next (i j : ℕ) (k : Fin F.ends.count) : marks F (i+1) (j+1) k = marks F i j k := by
  rw [marks,marks,mesh_next]

theorem volume_next (i j : ℕ) : volume F (i+1) (j+1) = volume F i j := by
  rw [volume,volume,mesh_next]

theorem volume_step (i j : ℕ) :
    volume F i (j+1) = F.period^3 * volume F i j := by
  change (F.period ^ i / F.period ^ (j+1))⁻¹ ^ 3 =
    F.period^3 * (F.period ^ i / F.period ^ j)⁻¹ ^ 3
  rw [pow_succ F.period j,inv_div,inv_div,mul_comm (F.period ^ j),mul_div_assoc,mul_pow]

theorem volume_zero (j : ℕ) : volume F 0 j = (F.period ^ j)^3 := by
  change (F.period ^ 0 / F.period ^ j)⁻¹ ^ 3 = (F.period ^ j)^3
  rw [pow_zero,inv_div,div_one]

theorem mesh_zero (j : ℕ) : mesh F 0 j = Signal.step F j := by
  apply Subtype.ext
  change F.period ^ 0 / F.period ^ j = (F.period ^ j)⁻¹
  rw [pow_zero,one_div]

variable {F} {X : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V)
    (E : ℕ → ℕ → List Signal.Mark → X → X → Direction)

def outer (i j s : ℕ) (x y : X) (a : ι) : Direction :=
  C (volume F i j) * ∑ c, C (B.fold (a,c)) * ∑ k,
    C (F.ends.left c k) * E s j (marks F i j k) x y

theorem outer_coeff (i j s : ℕ) (x y : X) (a : ι) (n : ℕ) :
    coeff n (outer B E i j s x y a) =
      volume F i j * ∑ c, B.fold (a,c) * ∑ k,
        F.ends.left c k * coeff n (E s j (marks F i j k) x y) := by
  simp only [outer,coeff_C_mul,map_sum]

theorem outer_next (i j s : ℕ) (x y : X) (a : ι) (n : ℕ) :
    coeff n (outer B E (i+1) (j+1) (s+1) x y a) =
      volume F i j * ∑ c, B.fold (a,c) * ∑ k,
        F.ends.left c k * coeff n (E (s+1) (j+1) (marks F i j k) x y) := by
  simp only [outer_coeff,volume_next,marks_next]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem outer_graded (i j s : ℕ) (y : X)
    (h : ∀ k, Arm.Graded fun x => E s j (marks F i j k) x y) (a : ι) :
    Arm.Graded fun x => outer B E i j s x y a :=
  (Arm.Graded.constant _).mul (Arm.Graded.sum fun _ _ =>
    (Arm.Graded.constant _).mul (Arm.Graded.sum fun k _ =>
      (Arm.Graded.constant _).mul (h k)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
