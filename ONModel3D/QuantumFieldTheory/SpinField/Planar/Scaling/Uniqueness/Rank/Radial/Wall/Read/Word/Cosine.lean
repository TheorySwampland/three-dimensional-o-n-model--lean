module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

/-! # The two orientations of the inserted dipole

Appending the two marked sites preserves their order. The orientation
changes only the signs, so the same site table serves both terms. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi twoPoint)
open NonGaussian.Dipole (corr corr_dipole)

variable {ν : Thermal.Bond.State}

theorem corr_pair (hν : IsFreeBoundaryState betaChi ν) (Ω : Finset Site) (y : Fin 2 → Ω) :
    corr ν (letter ![true,false] Ω y) = twoPoint ν ((y 0).val - (y 1).val) := by
  simpa [letter,Fin.prod_univ_two,div_eq_mul_inv] using corr_dipole hν (y 0).val (y 1).val

private theorem append_pair {m : ℕ} (q : Fin m → Bool) (s : Fin 2 → Bool)
    (Ω : Finset Site) (x : Fin m → Ω) (y : Fin 2 → Ω) :
    Thermal.Heat.Sign.charge (Fin.append q s)
      (Fin.append (fun i => (x i).val) (fun i => (y i).val)) =
    letter q Ω x * letter s Ω y := by
  simp only [Thermal.Heat.Sign.charge,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    Thermal.Heat.Sign.single,letter]

theorem pair_letters (ν : Thermal.Bond.State) {m : ℕ} (q : Fin m → Bool) (Ω : Finset Site)
    (x : Fin m → Ω) (y : Fin 2 → Ω) :
    Thermal.Infrared.Replica.pair ν (letter q Ω x) (letter ![true,false] Ω y) =
      let w := Fin.append (fun i => (x i).val) (fun i => (y i).val)
      (corr ν (Thermal.Heat.Sign.charge (Fin.append q ![true,false]) w) +
        corr ν (Thermal.Heat.Sign.charge (Fin.append q ![false,true]) w)) / 2 := by
  have h : letter ![false,true] Ω y = (letter ![true,false] Ω y)⁻¹ := by
    simp [letter,Fin.prod_univ_two,mul_comm]
  dsimp only
  rw [append_pair q ![true,false] Ω x y,append_pair q ![false,true] Ω x y,h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
