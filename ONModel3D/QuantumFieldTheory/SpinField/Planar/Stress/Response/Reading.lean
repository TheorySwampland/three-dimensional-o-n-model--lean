module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Diagonal

/-! Read the diagonal component on a planar curl. Both magnetic windows
select the first real component. The only coincidence configurations discarded
in identifying the kernel have product volume zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (axisDerivative_comm compact_axisDerivative
  tsupport_axisDerivative_subset)
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {Δ B : ℝ}

private theorem first_color (f : RealTest) (x : Point 2) (i : Fin 2) :
    componentTest (N := 2) 0 f x i = if i = 0 then f x else 0 := by
  rw [componentTest_apply]
  change f x * (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) i = _
  simp [PiLp.single_apply]

theorem first_pair_density (u : Test) (F : Point 2 → (Fin 2 → Fin 2) → Config 2 2 → ℝ)
    (p : Triple) :
    spinTestDensity u.magnetic F p =
      F p.1 (fun _ => 0) p.2 * (u.left (p.2 0) * u.right (p.2 1)) := by
  rw [spinTestDensity, Finset.sum_eq_single_of_mem (fun _ => 0) (Finset.mem_univ _)]
  · simp only [Fin.prod_univ_two, Test.magnetic, Matrix.cons_val_zero,
      Matrix.cons_val_one, first_color, ite_true]
  · intro l _ hl
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hl
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    change l i ≠ 0 at hi
    fin_cases i
    · exact (first_color u.left (p.2 0) (l 0)).trans (ite_eq_right hi)
    · exact (first_color u.right (p.2 1) (l 1)).trans (ite_eq_right hi)

private theorem diagonal_smul (hg : G.IsConformal (fun _ => Δ)) {p : Triple}
    (hp : Function.Injective (Fin.cons p.1 p.2)) (r : ℝ) :
    G 3 (Fin.cons (.inr (r • polarization .diagonal)) (fun _ => .inl 0))
      (Fin.cons p.1 p.2) = r * diagonalEntry G p := by
  let l : Fin 3 → Fin 2 ⊕ Tensor := fun _ => .inl 0
  let x : Config 2 3 := Fin.cons p.1 p.2
  have h := (hg.stress 3 l x hp 0).1.map_smul r (polarization .diagonal)
  have hl (A : Tensor) : Function.update l 0 (.inr A) =
      Fin.cons (.inr A) (fun _ => .inl 0) := by
    funext i
    fin_cases i <;> rfl
  have hx : x = ![p.1, p.2 0, p.2 1] := by
    funext i
    fin_cases i <;> rfl
  have he : diagonalEntry G p =
      G 3 (Fin.cons (.inr (polarization .diagonal)) (fun _ => .inl 0)) x := by
    rw [hx]
    unfold diagonalEntry
    apply congrArg (fun e => G 3 e _)
    funext i
    fin_cases i <;> rfl
  rw [he]
  simpa only [hl, Function.update_eq_self, smul_eq_mul] using! h

theorem reading_diagonal (hg : G.IsConformal (fun _ => Δ)) (hi : IsStressInsertion G Δ B T)
    (u : Test) :
    reading T u .diagonal =
      ∫ p, diagonalEntry G p *
        packet (axisDerivative 0 (axisDerivative 1 u.stream)) u.left u.right p := by
  rw [reading, (hi.separated 2 u.magnetic u.compact_magnetic _
    (u.isWindow .diagonal) (u.separated .diagonal)).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_injective_cons 2] with p hp
  rw [first_pair_density, Test.window, velocity_diagonal]
  change G 3 (Fin.cons (.inr (_ • _)) (fun _ => .inl 0)) (Fin.cons p.1 p.2) * _ = _
  rw [diagonal_smul hg hp, packet]
  ring

/-- For remote stream functions both derivatives can be placed on the
diagonal kernel, since the undifferentiated packet is already separated. -/
theorem reading_curl (hg : G.IsConformal (fun _ => Δ)) (hi : IsStressInsertion G Δ B T)
    (u : Test) (hs : ∀ p ∈ tsupport (packet u.stream u.left u.right),
      Function.Injective (Fin.cons p.1 p.2)) :
    reading T u .diagonal =
      ∫ p, diagonalCurl G p * packet u.stream u.left u.right p := by
  let : Measure.IsAddHaarMeasure (volume : Measure Triple) := Insertion.windowVolume 2
  let P := packet u.stream u.left u.right
  have hc : HasCompactSupport P :=
    packet_compact u.compact_stream u.compact_left u.compact_right
  have hp : ContDiff ℝ ∞ P := packet_smooth ..
  have hd : ContDiff ℝ ∞ (centerDerivative 1 P) :=
    (hp.fderiv_right (by simp)).clm_apply contDiff_const
  have h₀ := transpose_derivative (F := diagonalEntry G) (move 0) hd
    (hc.fderiv_apply ℝ (move 1))
    fun p h => diagonal_smooth hg (hs p (tsupport_fderiv_apply_subset ℝ (move 1) h))
  have h₁ := transpose_derivative (F := centerDerivative 0 (diagonalEntry G))
    (move 1) hp hc fun p h => smooth_centerDerivative (diagonal_smooth hg (hs p h)) 0
  rw [reading_diagonal hg hi u, ← packet_centerDerivative, ← packet_centerDerivative]
  exact h₀.trans ((congrArg Neg.neg h₁).trans (neg_neg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
