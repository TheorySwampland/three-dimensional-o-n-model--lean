module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Touch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Linearity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Leaf

/-! Sum the measured inner and outer ends of every point chain at the magnetic weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

variable {N : Tuning κ} {q : J} (ha : Room.Ample F N F.bound) (hf : Fit F)

include hx h₀ in
theorem inward_sum (σ : Rooted × ℕ → Family) (hσ : Measurable σ)
    (G : F.Quantity o ℕ) (hg : G.weight = Weight.one)
    (t : Rooted) (hp : Funded (F.read o σ hσ) F.remain t) :
    Sums (fun n => π (factor u x D M G n) * word D M π o u x (σ (t,n)))
      (π (read o u x D M (F.tally (F.read o σ hσ) F.remain G hg) t)) := by
  intro μ
  have hv := tally D M (F.read o σ hσ) F.remain G hg hx h₀ hp (μ.comp π.toLinearMap)
  refine hv.congr_fun fun n => ?_
  dsimp only
  rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul π]
  rfl

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (A : Motor F N r o)
    (h₁ : ∀ n, π (factor u x D M A.first n) = q^(n+1))
    (h₂ : ∀ n, π (factor u x D M A.zeroth n) = q^n)

include hx h₀ ha

omit [Fintype κ] [DiscreteMeasurableSpace κ] in
include h₂ in
theorem husk_sum (t : Rooted) :
    Sums (fun n => q^n * word D M π o u x (F.husk N (t,n)))
      (π (read o u x D M (F.husks N A.zeroth A.zeroth_weight) t)) := by
  refine (inward_sum D M π hx h₀ (F.husk N) (F.measurable_husk N) A.zeroth
    A.zeroth_weight t (ha.husk_price t.1 t.2.1 t.2.2)).congr fun n => ?_
  rw [h₂]

omit [Fintype κ] [DiscreteMeasurableSpace κ] in
include h₁ hf in
theorem edge_sum (t : Rooted) (i : κ) :
    Sums (fun n => Annulus.stem F N (word D M π o u x) q t n i)
      (endpoints D M π A u x t i) := by
  have he (k) := inward_sum D M π hx h₀ (F.stem N k) (F.measurable_stem N k) A.first
    A.first_weight t (ha.stem_price hf t.1 t.2.1 t.2.2 k)
  refine (Sums.weighted he (F.ends.right i)).congr fun n => ?_
  simp only [h₁,Annulus.stem,Finset.mul_sum,mul_smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
