module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Chart
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A finite union of thickened sections eventually embeds in the
periodic quotient. The two and three row choices have the required
spacing, os/vector/bridge.md, lines 21, 40–44 and 61. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open Filter PhaseDiagram

variable {K : Type} [Fintype K] {L w : ℕ}

theorem eventually_chart (k : Fin 3) (t : K → ℤ) (hw : 0 < w) (hL : 8*w ≤ L)
    (hd : ∀ b c, b ≠ c → (16:ℤ)*w < |t b - t c|)
    {ι : Type*} {l : Filter ι} {T : ι → Type}
    [∀ a, AddCommGroup (T a)] [∀ a, DecidableEq (T a)] {p : ∀ a, Site →+ T a}
    (hp : ∀ S : Finset Site, ∀ᶠ a in l, Set.InjOn (p a) (S : Set Site)) :
    ∀ᶠ a in l, Chart (p a) k L w t := by
  let U := Finset.univ.biUnion fun b => slab k L (t b) (8*w)
  have hs (b : K) : slab k L (t b) (8*w) ⊆ U :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hx⟩
  filter_upwards [hp U] with a ha
  refine ⟨hw, hL, fun b => ha.mono (hs b), ?_⟩
  intro b c hbc
  have hsep : Disjoint (slab k L (t b) (8*w)) (slab k L (t c) (8*w)) :=
    slab_disjoint k L (by have := hd b c hbc; omega)
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hz'
  have hyx := ha (hs c hy) (hs b hx) he
  exact Finset.disjoint_left.mp hsep hx (hyx ▸ hy)

theorem eventually_dyadic_chart (k : Fin 3) (t : K → ℤ) (hw : 0 < w) (hL : 8*w ≤ L)
    (hd : ∀ b c, b ≠ c → (16:ℤ)*w < |t b - t c|) :
    ∀ᶠ n in atTop, Chart (dyadicProjection n) k L w t :=
  eventually_chart k t hw hL hd eventually_injOn_dyadic

theorem pair_times (hw : 0 < w) :
    ∀ b c : Fin 2, b ≠ c → (16:ℤ)*w <
      |![0, (↑(2*(100*w)) : ℤ)+2] b - ![0, (↑(2*(100*w)) : ℤ)+2] c| := by
  intro b c hbc
  fin_cases b <;> fin_cases c <;> simp [lt_abs] at hbc ⊢ <;> omega

theorem triple_times (hw : 0 < w) :
    ∀ b c : Fin 3, b ≠ c → (16:ℤ)*w <
      |![0, 1+(↑(100*w) : ℤ), (↑(2*(100*w)) : ℤ)+2] b -
       ![0, 1+(↑(100*w) : ℤ), (↑(2*(100*w)) : ℤ)+2] c| := by
  intro b c hbc
  fin_cases b <;> fin_cases c <;> simp [lt_abs] at hbc ⊢ <;> omega

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
