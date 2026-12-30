module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Height

/-! The coordinates of a frozen table may be partitioned between
tiles in any order. Each tile has the plain Gaussian grid with no
extra public draw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split

open MeasureTheory
open Recovery.Letter.Quantize (Plan)
open UniqueCFT.Report (Law)
open UniqueCFT.Geometry.Sector.Level.Mesh (Index)

variable {I J D : Type} {s : ℕ}

abbrev Digits (s : ℕ) (I : Type) := Unit × (I × Fin 2 → Index s)

def plain (hs : 0 < s) : Plan Unit (Measure.dirac ()) where
  height _ := ()
  measurable := measurable_const
  positive := by rintro ⟨⟩; simp
  m := s
  size := hs

def flatten (e : D × J ≃ I) (s : ℕ) : (D → Digits s J) ≃ (I × Fin 2 → Index s) where
  toFun w k := (w (e.symm k.1).1).2 ((e.symm k.1).2,k.2)
  invFun z d := ((),fun k => z (e (d,k.1),k.2))
  left_inv w := by
    funext d
    refine Prod.ext (Subsingleton.elim _ _) ?_
    funext k
    simp only [e.symm_apply_apply]
  right_inv z := by
    funext k
    simp only [Prod.mk.eta,e.apply_symm_apply]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]

def symbol (hs : 0 < s) (u : I × Fin 2 → ℝ) : Law (Digits s I) :=
  ((plain hs).partition _).law (F := fun _ => u) measurable_const

theorem symbol_mass (hs : 0 < s) (u : I × Fin 2 → ℝ) (w : Digits s I) :
    (symbol hs u).mass w = Plan.chance w.2 u := by
  rcases w with ⟨⟨⟩,w⟩
  refine ((plain hs).mass_eq (F := fun _ => u) measurable_const () w).trans ?_
  simp [plain]

omit [DecidableEq I] in
theorem flatten_mass (e : D × J ≃ I) (hs : 0 < s) (u : I × Fin 2 → ℝ)
    (v : D → J × Fin 2 → ℝ) (hv : ∀ d k, u (e (d,k.1),k.2) = v d k)
    (w : D → Digits s J) :
    (Law.array fun d => symbol hs (v d)).mass w = Plan.chance (flatten e s w) u := by
  change (∏ d, (symbol hs (v d)).mass (w d)) = _
  simp_rw [symbol_mass]
  rw [Plan.chance,Fintype.prod_prod_type,← e.prod_comp,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [Plan.chance,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
  simp only [flatten,Equiv.coe_fn_mk,e.symm_apply_apply]
  rw [hv d (j,k)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split
end
