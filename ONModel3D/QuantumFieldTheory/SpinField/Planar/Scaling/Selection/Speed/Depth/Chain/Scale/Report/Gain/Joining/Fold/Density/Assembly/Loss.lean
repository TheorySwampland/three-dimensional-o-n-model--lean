module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Assembly.Price

/-! The coefficient loss combines the posterior completion, the offset-free transport and the local test error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly

open Finset Reference Filter
open Real (exp)
open Meet (PositiveScale window)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Scope (volume volume_one count)
open scoped Classical

variable {l : Filter ℕ} {a : ℕ → ℝ} {k r m n N M h P u : ℕ}

def loss (k : ℕ) (Q Y Z B D E J H C τ ε O I : ℝ) :=
  Transition.total k τ ε (spill k Q Y Z B D E H) (carry Q B E J) C D
    (size Q Y) (B*size Q Y) (B*D) + O*I*size Q Y

theorem loss_rapid {Q Y Z B D E J H C τ ε O I : ℕ → ℝ}
    (ha : PositiveScale l a) (k : ℕ) (hQ : Bounded l a Q)
    (hY : Bounded l a Y) (hZ : Bounded l a Z) (hB : Bounded l a B) (hD : Bounded l a D)
    (hE : Rapid l a E) (hJ : Rapid l a J) (hH : Rapid l a H) (hC : Bounded l a C)
    (hτ : Rapid l a τ) (hε : Rapid l a ε) (hO : Bounded l a O) (hI : Rapid l a I) :
    Rapid l a (fun s => loss k (Q s) (Y s) (Z s) (B s) (D s) (E s) (J s) (H s)
      (C s) (τ s) (ε s) (O s) (I s)) := by
  have hV := size_bound ha hQ hY
  exact (Transition.total_rapid ha k hτ hε (spill_rapid ha k hQ hY hZ hB hD hE hH)
    (carry_rapid ha hQ hB hE hJ) hC hD hV (hB.mul hV) (hB.mul hD)).add
      ((hO.times hI).mul hV) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly
end
