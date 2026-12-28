module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Result

/-! Prepare the grid simultaneously for all lattice and finite
trials. Only a local comparison on prepared trials is needed for the
two uniform estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

open Filter Finset StatisticalMechanics Scale Grid Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian (boxSum)

variable {ν : State} {α C U B : ℝ} {J : ℕ} {d : Rate}
    (h : Growth ν α C) (a : Reserve α J)
    (hh : 0 < step J) (hf : step J ≤ tolerance α) (hκ : 4*d.α ≤ tolerance α)
    (hU : 0 ≤ U) (hB : 0 ≤ B)

private theorem prepared (d : Rate) (h : Growth ν α C) (a : Reserve α J)
    (hh : 0 < step J) (hf : step J ≤ tolerance α) (hU : 0 ≤ U) (B : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} (t : Grid ν R N), t.Matches a C i →
      N^(4*d.p) ≤ R → t.Prepared U B := by
  filter_upwards [eventually_prepared h.pos h.small hh hf C U B hU] with N hp R i t hm hr
  exact hp t hm.growth hm.constant hm.steps
    ((pow_le_pow_right₀ t.size.one (by have := d.degree; omega : 4 ≤ 4*d.p)).trans hr)

include h hh hf hκ hU hB

theorem raw_of_inductive
    (hs : ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {c : Site} {D : Finset Site}
      (t : Grid ν R N) (g : Gap c R D),
      t.Matches a C i → 1/g.width ≤ N^t.β → N^(4*d.p) ≤ R →
      t.tail g d.C d.α → t.Prepared U B →
        t.Inductive (t.U g D) (t.W g D) ν (boxSum ν R)
          (D ∪ g.P ∪ t.W g D) g.P (truth D) B) :
    a.raw h.free C d := by
  apply a.raw_of_quarter h hκ
  filter_upwards [prepared d h a hh hf hU B, hs] with N hp he
  intro R i c D t g hm hw hr ht
  have p := hp t hm hr
  exact t.quarter_of_inductive g (resamplesWindow_of_gibbs (free_isGibbs h.free) _)
    hw (g.middle_inner.mono_right Geometry.region_middle) p hB
    (by rw [hm.growth]; exact hκ) (he t g hm hw hr ht p)

theorem finite_of_inductive (l : ℕ)
    (hs : ∀ᶠ N : ℝ in atTop, ∀ {n b i : ℕ} {M δ m : ℝ} (g : Problem n M δ m b)
      (t : Grid ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) (u : Fin n → ℝ),
      0 < b → Range d l M δ m → u ∈ cube (Fin n) → t.Matches a C i →
      1/G.width ≤ N^t.β → (M*m^3)^d.p ≤ N → N^(4*d.p) ≤ g.R →
      t.finiteTail g G k u d.C d.α → t.Prepared U B →
        t.Inductive (t.U G g.J) (t.W G g.J) g.μ (boxSum ν b) g.W G.P (g.seen k u) B) :
    a.finite ν C d l := by
  apply a.finite_of_quarter h hκ l
  filter_upwards [prepared d h a hh hf hU B, hs] with N hp he
  intro n b i M δ m g t G k u hb hr hu hm hw hM hR ht
  have p := hp t hm hR
  exact t.quarter_of_inductive G (g.resamples hb) hw
    (G.middle_inner.mono_right Geometry.region_middle) p hB (by rw [hm.growth]; exact hκ)
    (he g t G k u hb hr hu hm hw hM hR ht p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve
