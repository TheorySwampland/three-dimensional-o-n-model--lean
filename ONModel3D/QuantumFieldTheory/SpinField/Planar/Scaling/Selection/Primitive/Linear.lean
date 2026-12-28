module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Bound

/-! A coefficient recurrence for an isolated stationary arc. The
right hand side uses only lower coefficients of the unknown series,
and the same inverse bound holds for every positive order. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear

open PowerSeries Selection.Terminal Selection.Rank Selection.Geometric Selection.Projection
open UniqueCFT.Rigidity.Approx (Conv)
open Filter Topology

variable {ι α β : Type} [Fintype ι]

structure Recurrence (T : Observation ι α) (a : Arc ι) where
  k : ℕ
  r : ℕ
  z : ι → α
  p : ι → Series
  U : Matrix ι ι Series
  v : ι → Series
  B : ℝ
  order : k < r
  positive : 0 < B
  reading : ∀ i, Conv (T.lift a (z i))
  initial : ∀ i, Conv (p i)
  centered : ∀ i, constantCoeff (p i) = 0
  columns : ∀ i j, Conv (U i j)
  vanishes : ∀ j, constantCoeff (v j) = 0
  factor : ∀ i, a (MvPowerSeries.X i) = p i + X^r * ∑ j, U i j * v j
  step : ∀ n > 0, ∃ b : Arc ι, (∀ i, b (MvPowerSeries.X i) = cut p U v r n i) ∧
    ∑ j, ‖coeff n (v j)‖ ≤ B * ∑ i, ‖coeff (r+n+k) (T.lift a (z i) - T.lift b (z i))‖

variable [CommRing α] [Algebra ℂ α] {T : Observation ι α} {F : ι → Formal ι}
    {a : Arc ι} {g : β → Formal ι}

theorem recurrence (H : ObservationAlgebra T) (hr : Reads F T.response)
    (ht : Includes T) (hj : JetReading F T) (ha : IsLocalHom a)
    (hf : ∀ i, a (F i) = 0) (hg : ∀ j, Conv (g j)) (hc : ∀ j, Conv (a (g j)))
    (hi : Isolated F g a) : Nonempty (Recurrence T a) := by
  classical
  obtain ⟨k,z,Q,d,hz,hQ,hd,hl,he⟩ := prepare (T := T) (a := a)
    (full_rank H hr ht ha hf hg hc hi)
  choose c hcol hlow hlim using fun j => high_column hr hj ha hf (Q.adjugate.col j)
    (k := k) (fun w hw => X_pow_dvd_iff.mp (hl w hw j))
  let D (i j : ι) := delta T a (z i) (c j) k
  have hd0 : constantCoeff (d : Series) ≠ 0 := (d.isUnit.map constantCoeff).ne_zero
  have ht' (i j) : Tendsto (D i j) atTop
      (𝓝 (if i = j then constantCoeff (d : Series) else 0)) := by
    rw [← he]
    exact hlim j (z i)
  obtain ⟨B,hB,N₀,hN₀⟩ := inverse_bound D hd0 ht'
  let r := k+N₀+1
  have hkr : k < r := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  let p (i) := part (r+k+1) (a (MvPowerSeries.X i))
  have hp (i) : constantCoeff (p i) = 0 := by
    unfold p
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_part,ite_eq_left (Nat.succ_pos _),
      coeff_zero_eq_constantCoeff_apply]
    exact centered_coordinate a ha i
  obtain ⟨v,hv,hs⟩ := factor_tail Q hd r (fun i => a (MvPowerSeries.X i))
  refine ⟨⟨k,r,z,p,Q.adjugate,v,B,hkr,hB,hz,fun _ => part_conv _ _,hp,hQ,hv,hs,?_⟩⟩
  intro n hn
  obtain ⟨b,hb⟩ := cut_arc p Q.adjugate v (Nat.zero_lt_of_lt hkr) hp n
  refine ⟨b,hb,?_⟩
  let N := k+N₀+n
  have hN : N+1 = r+n := by unfold N r; omega
  have he' (i) : coeff (r+n+k) (T.lift a (z i) - T.lift b (z i)) =
      ∑ j, coeff n (v j) * D i j N :=
    step_response T (z i) c hcol (fun j => hlow j _ (hz i)) hs hb hN (by unfold N; omega)
  simp only [he']
  exact hN₀ N (by unfold N; omega) (fun j => coeff n (v j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear
