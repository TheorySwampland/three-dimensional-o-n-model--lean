module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Vector

/-! The two designated bits carry the same signed permutation as the
observed spin. The background table is fixed because its input is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open UniqueCFT.Report (Law)

variable {I A : Type}

def tagged (v : Equiv.Perm A) (g : Spin) : Equiv.Perm (A × Tag.Bits) :=
  Equiv.prodCongr v (Signed.action Bool.not (fun b => Bool.not_not b) g)

theorem mark (v : Equiv.Perm A) (g : Spin) (j : Fin 2) (a : A × Tag.Bits) :
    Tag.mark j ((tagged v g).symm a) = g.sign j * Tag.mark (g.perm j) a := by
  change Tag.sign (g.pull Bool.not a.2 j) = g.sign j * Tag.sign (a.2 (g.perm j))
  unfold Signed.pull Signed.twist Signed.sign
  cases g.flip j <;> cases a.2 (g.perm j) <;> simp [Tag.sign]

variable [Fintype A]

theorem response {p : Equiv.Perm I} {g : Spin} {v : Equiv.Perm A}
    {R : Tag.Vector I → Law A} (h : (Signed.pair p g).Compatible R v) (e : Tag.Gain) (t : ℝ) :
    (Signed.pair p.optionCongr g).Compatible (Tag.channel e R t) (tagged v g) := by
  rintro x ⟨a,b⟩
  have hz := h 0 a
  rw [Signed.vector_zero] at hz
  have h₁ : Tag.source ((Signed.pair p.optionCongr g).vector x) =
      (Signed.pair p g).vector (Tag.source x) := rfl
  have h₂ : Tag.extra ((Signed.pair p.optionCongr g).vector x) = g.vector (Tag.extra x) := rfl
  change ((e.mix (R 0) (R (Tag.source ((Signed.pair p.optionCongr g).vector x)))).mass (v.symm a) *
    (e.law t (Tag.extra ((Signed.pair p.optionCongr g).vector x))).mass (g.pull Bool.not b)) =
      (e.mix (R 0) (R (Tag.source x))).mass a * (e.law t (Tag.extra x)).mass b
  rw [h₁,h₂,Signed.bit_mass]
  simp only [Tag.Gain.mix,h (Tag.source x) a,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
